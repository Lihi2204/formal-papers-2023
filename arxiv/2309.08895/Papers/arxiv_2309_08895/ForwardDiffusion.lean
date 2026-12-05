module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Semantic Communications", arXiv:2309.08895 (v1), https://arxiv.org/abs/2309.08895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2309_08895.ChannelModel
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Notation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Forward Diffusion Process, Variational Bound, Training Loss, and Reverse Sampling
Formalizes the forward channel-adapted diffusion process, terminal Kullback–Leibler divergence
matching, step-selection objective analysis, finite-horizon variational upper bound (ELBO)
decomposition, Rao-Blackwellized noise-prediction loss, and reverse sampling algorithm of
Channel Denoising Diffusion Models (CDDM).
## Main declarations
* Forward diffusion: `Papers.«arxiv-2309.08895».initialSource`, `forwardStepKernel`,
  `forwardMarginal`, `forwardMarginal_eq_multivariateGaussian`, `forwardReparam`,
  `forwardMarginal_eq_map_forwardReparam`.
* Terminal KL matching: `klDiv_forwardMarginal_received_eq_zero`,
  `toReal_klDiv_forwardMarginal_received`, `klDiv_forwardMarginal_received_eq_zero_iff`.
* Step selection: `rawStepObjective`, `rawStepObjective_strictAnti`,
  `repairedStepObjective`, `repairedStepObjective_eq_zero_iff`, `cappedStepSelection`.
* Variational bound: `variational_nll_le_elbo`, `ChainPath`, `chainLast`, `chainAt`,
  `markovChainMarginal`, `forwardPathMeasure`, `elbo_telescoping_decomposition`,
  `posteriorAtStep`, `elbo_index_one_counterexample`.
* Posterior KL & training loss: `posteriorMeanTarget`, `predictedMean`,
  `posteriorMean_reparameterized_eq`, `klDiv_posterior_eq_weightedNoiseLoss`,
  `weightedNoiseLoss_le_mul_noiseLoss`, `mul_noiseLoss_le_weightedNoiseLoss`,
  `cddmStepLoss`, `cddmTrainingLoss`.
* Reverse sampling: `predictX0`, `reverseSampleStep`, `reverseSampleStep_one_eq`, `sampleCDDM`,
  `sampleCDDM_exact_recovery`, `ddimDeterministicMap`, `ddimDeterministicMap_marginal_eq`,
  `bayesPosteriorCovScalar`, `bayesPosteriorCov_posDef`.
## Source correspondence
Formalized from `CDDM.tex` (`arXiv:2309.08895v1`), Sections III-A
and III-B, under standard Lean axioms.
-/
@[expose] public section
universe u
noncomputable section
open MeasureTheory ProbabilityTheory Complex
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

namespace Papers.arxiv_2309_08895

/-! ### Forward diffusion process and noise reparameterization -/

/-- MMSE-attenuated initial clean source vector `\mathbf{x}_0 = \mathbf{W}_s \mathbf{x}`. -/
def initialSource {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    EuclideanSpace ℝ (Fin (2 * k)) := (mmseSignalMatrix h_c σ).toEuclideanLin x
@[simp] theorem initialSource_def {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * k))) :
    initialSource h_c σ x = (mmseSignalMatrix h_c σ).toEuclideanLin x := rfl

/-- One-step forward diffusion Markov transition kernel with mean `\sqrt{\alpha_t} \mathbf{x}_{t-1}`
and covariance `(1 - \alpha_t) \mathbf{W}_n^2`. -/
def forwardStepKernel {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (t : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin (2 * k))) (EuclideanSpace ℝ (Fin (2 * k))) where
  toFun x_prev := ProbabilityTheory.multivariateGaussian (Real.sqrt (α t) • x_prev) ((1 - α t) •
    W_n ^ 2)
  measurable' := measurable_multivariateGaussian.comp
    ((by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin (2 * k)) ↦ Real.sqrt (α t) • x).prodMk
      measurable_const)
@[simp] theorem forwardStepKernel_apply {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (t : ℕ)
    (x_prev : EuclideanSpace ℝ (Fin (2 * k))) : forwardStepKernel α W_n t x_prev =
      ProbabilityTheory.multivariateGaussian (Real.sqrt (α t) • x_prev) ((1 - α t) • W_n ^ 2) := rfl

instance instIsMarkovKernelForwardStepKernel {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (t : ℕ) :
    IsMarkovKernel (forwardStepKernel α W_n t) :=
  ⟨fun x_prev ↦ by rw [forwardStepKernel_apply]; infer_instance⟩

/-- Marginal distribution `q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h}_r)` of the forward
channel-adapted diffusion process at step `t`. -/
def forwardMarginal {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) : ℕ → Measure (EuclideanSpace ℝ (Fin (2 * k)))
  | 0 => Measure.dirac x₀
  | t + 1 => (forwardMarginal α W_n x₀ t).bind (forwardStepKernel α W_n (t + 1))
@[simp] theorem forwardMarginal_zero {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k))) :
    forwardMarginal α W_n x₀ 0 = Measure.dirac x₀ := rfl
@[simp] theorem forwardMarginal_succ {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) :
    forwardMarginal α W_n x₀ (t + 1) = (forwardMarginal α W_n x₀ t).bind (forwardStepKernel α W_n
      (t + 1)) := rfl

instance instIsProbabilityMeasureForwardMarginal {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) :
    IsProbabilityMeasure (forwardMarginal α W_n x₀ t) := by
  induction t with
  | zero => rw [forwardMarginal_zero]; infer_instance
  | succ t _ => rw [forwardMarginal_succ]; infer_instance
private lemma posSemidef_sq_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : (A ^ 2).PosSemidef := by
  have hT : Aᵀ = A := by simpa using hA.isHermitian.eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp only [sq, Matrix.conjTranspose_apply, Matrix.mul_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← congrFun (congrFun hT k) i, ← congrFun (congrFun hT j) k]; simp [mul_comm]
  · rw [star_trivial, sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hT]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ x) i)
private lemma bind_multivariateGaussian_smul {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) (a : ℝ) :
    (ProbabilityTheory.multivariateGaussian m S₁).bind
        (fun y ↦ ProbabilityTheory.multivariateGaussian (a • y) S₂) =
      ProbabilityTheory.multivariateGaussian (a • m) (a ^ 2 • S₁ + S₂) := by
  let κ : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ ProbabilityTheory.multivariateGaussian (a • y) S₂, measurable_multivariateGaussian.comp
      ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ a • y).prodMk measurable_const)⟩
  have hκ : IsMarkovKernel κ := ⟨fun y ↦ inferInstanceAs
    (IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian (a • y) S₂))⟩
  change (ProbabilityTheory.multivariateGaussian m S₁).bind κ = _
  apply Measure.ext_of_charFun; funext ξ; rw [Measure.charFun_bind _ κ.aemeasurable]
  have hinner : (fun y : EuclideanSpace ℝ (Fin n) ↦ charFun (κ y) ξ) = fun y ↦
      Complex.exp (Complex.ofReal ⟪y, a • ξ⟫ * Complex.I) *
        Complex.exp (-(ξ.ofLp ⬝ᵥ S₂.mulVec ξ.ofLp / 2 : ℂ)) := funext fun y ↦ by
    change charFun (ProbabilityTheory.multivariateGaussian (a • y) S₂) ξ = _
    rw [charFun_multivariateGaussian hS₂ ξ, sub_eq_add_neg, Complex.exp_add]
    congr 2; rw [real_inner_smul_right, real_inner_comm y ξ, ← real_inner_smul_right]
  rw [hinner, integral_mul_const, ← charFun_apply, charFun_multivariateGaussian hS₁ (a • ξ),
    charFun_multivariateGaussian ((hS₁.smul (sq_nonneg a)).add hS₂) ξ, ← Complex.exp_add]
  congr 1
  have hquad : (((a • ξ).ofLp ⬝ᵥ S₁.mulVec (a • ξ).ofLp : ℝ) : ℂ) =
      (((ξ.ofLp ⬝ᵥ (a ^ 2 • S₁).mulVec ξ.ofLp : ℝ) : ℂ)) := congrArg (fun r : ℝ ↦ (r : ℂ)) <| by
    change (a • ξ.ofLp) ⬝ᵥ S₁.mulVec (a • ξ.ofLp) = ξ.ofLp ⬝ᵥ (a ^ 2 • S₁).mulVec ξ.ofLp
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, ← sq, Matrix.smul_mulVec,
      dotProduct_smul]
  rw [show (⟪a • ξ, m⟫ : ℂ) = (⟪ξ, a • m⟫ : ℂ) by simp [real_inner_smul_left,
    real_inner_smul_right], hquad, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]; ring

/-- Closed-form conditional distribution of the `t`-step forward diffused state:
`q(\mathbf{x}_t \mid \mathbf{x}_0, \mathbf{h}_r) =`
`\mathcal{N}(\sqrt{\bar{\alpha}_t} \mathbf{x}_0, (1 - \bar{\alpha}_t) \mathbf{W}_n^2)`. -/
theorem forwardMarginal_eq_multivariateGaussian {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) {W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} (hWn : W_n.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) :
    forwardMarginal α W_n x₀ t = ProbabilityTheory.multivariateGaussian
      (Real.sqrt (cumAlpha α t) • x₀) ((1 - cumAlpha α t) • W_n ^ 2) := by
  have hWn2 : (W_n ^ 2).PosSemidef := posSemidef_sq_of_posSemidef hWn
  induction t with
  | zero => rw [forwardMarginal_zero, cumAlpha_zero, Real.sqrt_one, one_smul, sub_self, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]
  | succ t ih =>
    have h1sub_t : 0 ≤ 1 - cumAlpha α t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht; · rw [cumAlpha_zero, sub_self]
      · exact (one_sub_cumAlpha_pos α hpos hlt ht).le
    have hk : ⇑(forwardStepKernel α W_n (t + 1)) = fun x_prev ↦
        ProbabilityTheory.multivariateGaussian
          (Real.sqrt (α (t + 1)) • x_prev) ((1 - α (t + 1)) • W_n ^ 2) := rfl
    rw [forwardMarginal_succ, ih, hk, bind_multivariateGaussian_smul _ (hWn2.smul h1sub_t)
        (hWn2.smul (sub_nonneg.mpr (hlt (t + 1)).le)) (Real.sqrt (α (t + 1))), smul_smul,
      ← Real.sqrt_mul (hpos (t + 1)).le (cumAlpha α t), cumAlpha_succ, mul_comm (α (t + 1))]
    congr 1; rw [Real.sq_sqrt (hpos (t + 1)).le, smul_smul, ← add_smul]; congr 1; ring

/-- Forward diffusion noise reparameterization map
`\mathbf{x}_t(\boldsymbol{\epsilon}) = \sqrt{\bar{\alpha}_t} \mathbf{x}_0 +`
`\sqrt{1 - \bar{\alpha}_t} \mathbf{W}_n \boldsymbol{\epsilon}`. -/
def forwardReparam {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) (ε : EuclideanSpace ℝ (Fin (2 * k))) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  Real.sqrt (cumAlpha α t) • x₀ + Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε
@[simp] theorem forwardReparam_def {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ)
    (ε : EuclideanSpace ℝ (Fin (2 * k))) : forwardReparam α W_n x₀ t ε =
      Real.sqrt (cumAlpha α t) • x₀ + Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε := rfl

/-- Pushing forward `\mathcal{N}(0, \mathbf{I}_{2k})` under `forwardReparam` produces
`forwardMarginal`. -/
theorem forwardMarginal_eq_map_forwardReparam {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) {W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} (hWn : W_n.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))).map
      (forwardReparam α W_n x₀ t) = forwardMarginal α W_n x₀ t := by
  let L : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := Real.sqrt (1 - cumAlpha α t) • W_n
  let c : EuclideanSpace ℝ (Fin (2 * k)) := Real.sqrt (cumAlpha α t) • x₀
  have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k))) =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) := by
    apply Measure.ext_of_charFun; funext ξ
    rw [charFun_multivariateGaussian Matrix.PosSemidef.one ξ, charFun_stdGaussian,
      inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hnorm : ‖ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ 1 *ᵥ ξ.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rw [← Complex.ofReal_pow, hnorm, neg_div]
  have hmap : forwardReparam α W_n x₀ t = fun ε ↦ L.toEuclideanLin ε + c := funext fun ε ↦ by
    dsimp only [L, c]; rw [forwardReparam_def, map_smul, LinearMap.smul_apply, add_comm]
  have h1sub : 0 ≤ 1 - cumAlpha α t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht; · rw [cumAlpha_zero, sub_self]
    · exact (one_sub_cumAlpha_pos α hpos hlt ht).le
  have hWnT : W_nᵀ = W_n := by simpa using hWn.isHermitian.eq
  have hcov : L * (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) * Lᵀ =
      (1 - cumAlpha α t) • W_n ^ 2 := by
    dsimp only [L]; rw [Matrix.mul_one, Matrix.transpose_smul, hWnT, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← sq, Real.sq_sqrt h1sub, sq]
  rw [hstd, hmap, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L c,
    LinearMap.map_zero, zero_add, hcov, forwardMarginal_eq_multivariateGaussian α hpos hlt hWn x₀ t]

/-! ### Terminal KL divergence matching and closed form -/

/-- When `\bar{\alpha}_m = 1 / (1 + \sigma^2)`, the Kullback–Leibler divergence between the
`m`-step forward marginal and the MMSE-equalized received distribution vanishes. -/
theorem klDiv_forwardMarginal_received_eq_zero {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ} (hσ : 0 ≤ σ)
    (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1) {m : ℕ}
    (hm : cumAlpha α m = 1 / (1 + σ ^ 2)) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    InformationTheory.klDiv (forwardMarginal α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) m)
      ((complexNoiseLaw k σ).map (rayleighNormalizedOutput h_c σ x)) = 0 := by
  have hpos_den : 0 < 1 + σ ^ 2 := by positivity
  rw [forwardMarginal_eq_multivariateGaussian α hpos hlt (posSemidef_mmseNoiseMatrix h_c σ),
    rayleigh_conditional_distribution h_c σ hσ x, initialSource_def,
    show Real.sqrt (cumAlpha α m) = 1 / Real.sqrt (1 + σ ^ 2) by
      rw [hm, Real.sqrt_div zero_le_one, Real.sqrt_one],
    show 1 - cumAlpha α m = σ ^ 2 / (1 + σ ^ 2) by rw [hm]; field_simp [hpos_den.ne']; ring,
    InformationTheory.klDiv_self]
private lemma inv_smul_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
private lemma toEuclideanLin_diagonal_apply {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ((Matrix.diagonal d).toEuclideanLin x).ofLp j = d j * x.ofLp j := by
  have hmul : ((Matrix.diagonal d).toEuclideanLin x).ofLp = (Matrix.diagonal d).mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) _ x
  rw [hmul, Matrix.mulVec_diagonal]
private lemma inner_sq_mmseNoiseMatrix_inv_initialSource {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (hh : ∀ i, h_c i ≠ 0) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    ⟪initialSource h_c σ x, ((mmseNoiseMatrix h_c σ) ^ 2)⁻¹.toEuclideanLin (initialSource h_c σ
      x)⟫ = ‖(channelModulusDiag h_c).toEuclideanLin x‖ ^ 2 := by
  set W_n := mmseNoiseMatrix h_c σ
  have hinv_diag : (W_n ^ 2)⁻¹ = Matrix.diagonal fun j : Fin (2 * k) ↦ (W_n j j ^ 2)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hpow : W_n ^ 2 = Matrix.diagonal fun j : Fin (2 * k) ↦ W_n j j ^ 2 := by
      dsimp only [W_n]; rw [mmseNoiseMatrix_def, Matrix.diagonal_pow]; congr 1; ext j; simp
    rw [hpow, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext j
    exact mul_inv_cancel₀ (pow_ne_zero 2 (mmseNoiseMatrix_diag_ne_zero h_c σ hh j))
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((W_n ^ 2)⁻¹.toEuclideanLin (initialSource h_c σ x)).ofLp j *
      (initialSource h_c σ x).ofLp j = (((channelModulusDiag h_c).toEuclideanLin x).ofLp j) ^ 2
  have hx₀ : (initialSource h_c σ x).ofLp j = mmseSignalMatrix h_c σ j j * x.ofLp j := by
    rw [initialSource_def, mmseSignalMatrix_def, toEuclideanLin_diagonal_apply]; simp
  rw [hinv_diag, toEuclideanLin_diagonal_apply, hx₀, channelModulusDiag_def,
    toEuclideanLin_diagonal_apply]
  have hd_ne : channelModulusVec h_c j ≠ 0 := by
    by_cases hj : j.val < k
    · rw [channelModulusVec_apply_lt h_c j hj]; exact norm_ne_zero_iff.mpr (hh ⟨j.val, hj⟩)
    · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
      rw [channelModulusVec_apply_ge h_c j hjge]; exact norm_ne_zero_iff.mpr (hh ⟨j.val - k, by
        omega⟩)
  have hden_pos : 0 < channelModulusVec h_c j ^ 2 + 2 * σ ^ 2 := by positivity
  rw [show mmseSignalMatrix h_c σ j j =
      channelModulusVec h_c j ^ 2 / (channelModulusVec h_c j ^ 2 + 2 * σ ^ 2) by
        rw [mmseSignalMatrix_def, Matrix.diagonal_apply_eq],
    show W_n j j = channelModulusVec h_c j / (channelModulusVec h_c j ^ 2 + 2 * σ ^ 2) by
      dsimp only [W_n]; rw [mmseNoiseMatrix_def, Matrix.diagonal_apply_eq]]
  field_simp [hd_ne, hden_pos.ne']

/-- Closed-form real-valued Kullback–Leibler divergence between the `m`-step forward marginal
and the MMSE-equalized received distribution for `m ≥ 1`, `σ > 0`, and nonzero channel gains. -/
theorem toReal_klDiv_forwardMarginal_received {k : ℕ} (h_c : Fin k → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hh : ∀ i, h_c i ≠ 0) (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1)
    {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    (InformationTheory.klDiv (forwardMarginal α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) m)
        ((complexNoiseLaw k σ).map (rayleighNormalizedOutput h_c σ x))).toReal =
      (k : ℝ) * (Real.log (σ ^ 2 / ((1 + σ ^ 2) * (1 - cumAlpha α m))) - 1 +
        (1 + σ ^ 2) * (1 - cumAlpha α m) / σ ^ 2) + ((1 + σ ^ 2) / (2 * σ ^ 2)) *
        (Real.sqrt (1 / (1 + σ ^ 2)) - Real.sqrt (cumAlpha α m)) ^ 2 *
        ‖(channelModulusDiag h_c).toEuclideanLin x‖ ^ 2 := by
  set W_n := mmseNoiseMatrix h_c σ; set x₀ := initialSource h_c σ x
  set a := cumAlpha α m; set b := 1 / (1 + σ ^ 2)
  have ha_pos : 0 < 1 - a := one_sub_cumAlpha_pos α hpos hlt hm
  have hden : 1 + σ ^ 2 ≠ 0 := by positivity
  have hb_sub : 1 - b = σ ^ 2 / (1 + σ ^ 2) := by dsimp only [b]; field_simp [hden]; ring
  have hb_pos : 0 < 1 - b := by rw [hb_sub]; positivity
  have hWn2 : (W_n ^ 2).PosDef := posDef_sq_mmseNoiseMatrix h_c σ hh
  have hrec : (complexNoiseLaw k σ).map (rayleighNormalizedOutput h_c σ x) =
      ProbabilityTheory.multivariateGaussian (Real.sqrt b • x₀) ((1 - b) • W_n ^ 2) := by
    rw [rayleigh_conditional_distribution h_c σ hσ.le x, ← initialSource_def, ← hb_sub,
      show 1 / Real.sqrt (1 + σ ^ 2) = Real.sqrt b by
        dsimp only [b]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
  rw [forwardMarginal_eq_multivariateGaussian α hpos hlt (posSemidef_mmseNoiseMatrix h_c σ), hrec,
    InformationTheory.toReal_klDiv_multivariateGaussian _ _ (hWn2.smul ha_pos) (hWn2.smul hb_pos)]
  have hdet_Wn2 : (W_n ^ 2).det ≠ 0 := hWn2.det_pos.ne'
  have hdet_ratio : ((1 - b) • W_n ^ 2).det / ((1 - a) • W_n ^ 2).det =
      ((1 - b) / (1 - a)) ^ (2 * k) := by
    rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, div_pow]; field_simp [hdet_Wn2,
      ha_pos.ne']
  have hinv₂ : ((1 - b) • W_n ^ 2)⁻¹ = (1 - b)⁻¹ • (W_n ^ 2)⁻¹ := inv_smul_matrix hb_pos.ne' hWn2
  have htrace : (((1 - b) • W_n ^ 2)⁻¹ * ((1 - a) • W_n ^ 2)).trace =
      ((1 - a) / (1 - b)) * (2 * k : ℝ) := by
    rw [hinv₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.nonsing_inv_mul (W_n ^ 2) (isUnit_iff_ne_zero.mpr hdet_Wn2), Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hquad : ⟪Real.sqrt b • x₀ - Real.sqrt a • x₀,
        ((1 - b) • W_n ^ 2)⁻¹.toEuclideanLin (Real.sqrt b • x₀ - Real.sqrt a • x₀)⟫ =
      (Real.sqrt b - Real.sqrt a) ^ 2 / (1 - b) * ‖(channelModulusDiag h_c).toEuclideanLin x‖ ^ 2
        := by
    rw [← sub_smul, hinv₂, map_smul, map_smul, LinearMap.smul_apply, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right,
      inner_sq_mmseNoiseMatrix_inv_initialSource h_c σ hh x]; ring
  rw [hdet_ratio, Real.log_pow, Fintype.card_fin, htrace, hquad, hb_sub]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [show (σ ^ 2 / (1 + σ ^ 2)) / (1 - a) = σ ^ 2 / ((1 + σ ^ 2) * (1 - a)) by
    field_simp [hden, ha_pos.ne']]
  push_cast; field_simp [hden, hσ2, ha_pos.ne']

/-- For `k ≥ 1`, `m ≥ 1`, `σ > 0`, and nonzero channel gains, the KL divergence between the
`m`-step forward marginal and the equalized received distribution vanishes iff
`\bar{\alpha}_m = 1 / (1 + \sigma^2)`. -/
theorem klDiv_forwardMarginal_received_eq_zero_iff {k : ℕ} (hk : 0 < k) (h_c : Fin k → ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hh : ∀ i, h_c i ≠ 0) (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin (2 * k))) :
    InformationTheory.klDiv (forwardMarginal α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) m)
      ((complexNoiseLaw k σ).map (rayleighNormalizedOutput h_c σ x)) = 0 ↔
      cumAlpha α m = 1 / (1 + σ ^ 2) := by
  refine ⟨fun hzero ↦ ?_, fun hm_eq ↦ klDiv_forwardMarginal_received_eq_zero h_c hσ.le α hpos hlt
    hm_eq x⟩
  set W_n := mmseNoiseMatrix h_c σ; set x₀ := initialSource h_c σ x
  have hWn2_psd : (W_n ^ 2).PosSemidef := posSemidef_sq_mmseNoiseMatrix h_c σ
  rw [forwardMarginal_eq_multivariateGaussian α hpos hlt (posSemidef_mmseNoiseMatrix h_c σ) x₀ m,
    rayleigh_conditional_distribution h_c σ hσ.le x] at hzero
  have hmeas_eq := InformationTheory.klDiv_eq_zero_iff.mp hzero
  have hcov_eq : (1 - cumAlpha α m) • W_n ^ 2 = (σ ^ 2 / (1 + σ ^ 2)) • W_n ^ 2 := by
    have hcov1 := TauCeti.Probability.covMatrix_multivariateGaussian (Real.sqrt (cumAlpha α m) • x₀)
      (hWn2_psd.smul (one_sub_cumAlpha_pos α hpos hlt hm).le)
    have hcov2 := TauCeti.Probability.covMatrix_multivariateGaussian
      ((1 / Real.sqrt (1 + σ ^ 2)) • (mmseSignalMatrix h_c σ).toEuclideanLin x)
      (hWn2_psd.smul (by positivity : 0 ≤ σ ^ 2 / (1 + σ ^ 2)))
    rw [← hcov1, ← hcov2, hmeas_eq]
  let j₀ : Fin (2 * k) := ⟨0, by omega⟩
  have hj₀_pos : 0 < (W_n ^ 2) j₀ j₀ := (posDef_sq_mmseNoiseMatrix h_c σ hh).diag_pos
  have hentry : (1 - cumAlpha α m) * (W_n ^ 2) j₀ j₀ = (σ ^ 2 / (1 + σ ^ 2)) * (W_n ^ 2) j₀ j₀ := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hcov_eq j₀) j₀
  have h1sub : 1 - cumAlpha α m = σ ^ 2 / (1 + σ ^ 2) := mul_right_cancel₀ hj₀_pos.ne' hentry
  have hden : 1 + σ ^ 2 ≠ 0 := by positivity
  field_simp [hden] at h1sub ⊢; linarith

/-! ### Step-selection objective analysis -/

/-- Uncentered step-selection objective `2\sigma^2 - (1 - \bar{\alpha}_m) / \bar{\alpha}_m`. -/
def rawStepObjective (α : ℕ → ℝ) (σ : ℝ) (m : ℕ) : ℝ := 2 * σ ^ 2 - (1 - cumAlpha α m) / cumAlpha
  α m
@[simp] theorem rawStepObjective_def (α : ℕ → ℝ) (σ : ℝ) (m : ℕ) : rawStepObjective α σ m =
    2 * σ ^ 2 - (1 - cumAlpha α m) / cumAlpha α m := rfl

/-- For `\alpha_i \in (0, 1)`, `rawStepObjective` is strictly decreasing in `m`. -/
theorem rawStepObjective_strictAnti (α : ℕ → ℝ) (σ : ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1) :
    StrictAnti (rawStepObjective α σ) := by
  intro m₁ m₂ hm
  have hrew : ∀ m, rawStepObjective α σ m = 2 * σ ^ 2 + 1 - (cumAlpha α m)⁻¹ := fun m ↦ by
    have hm_pos := cumAlpha_pos α hpos m; rw [rawStepObjective_def]; field_simp [hm_pos.ne']; ring
  rw [hrew m₂, hrew m₁]
  linarith [inv_strictAnti₀ (cumAlpha_pos α hpos m₂) (cumAlpha_strictAnti α hpos hlt hm)]

/-- On `Finset.Icc 1 T`, `rawStepObjective` attains its minimum at the terminal step `T`. -/
theorem rawStepObjective_min_on_Icc (α : ℕ → ℝ) (σ : ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1)
    {T m : ℕ} (hm : m ∈ Finset.Icc 1 T) : rawStepObjective α σ T ≤ rawStepObjective α σ m :=
  (rawStepObjective_strictAnti α σ hpos hlt).antitone (Finset.mem_Icc.mp hm).2

/-- Repaired step-selection objective `|\sigma^2 - (1 - \bar{\alpha}_m) / \bar{\alpha}_m|`. -/
def repairedStepObjective (α : ℕ → ℝ) (σ : ℝ) (m : ℕ) : ℝ := |σ ^ 2 - (1 - cumAlpha α m) /
  cumAlpha α m|

@[simp] theorem repairedStepObjective_def (α : ℕ → ℝ) (σ : ℝ) (m : ℕ) :
    repairedStepObjective α σ m = |σ ^ 2 - (1 - cumAlpha α m) / cumAlpha α m| := rfl

/-- For `0 < \bar{\alpha}_m`, `repairedStepObjective` vanishes iff
`\bar{\alpha}_m = 1 / (1 + \sigma^2)`. -/
theorem repairedStepObjective_eq_zero_iff (α : ℕ → ℝ) (σ : ℝ) {m : ℕ} (ha : 0 < cumAlpha α m) :
    repairedStepObjective α σ m = 0 ↔ cumAlpha α m = 1 / (1 + σ ^ 2) := by
  rw [repairedStepObjective_def, abs_eq_zero, sub_eq_zero]
  have hden : 1 + σ ^ 2 ≠ 0 := by positivity
  constructor <;> intro h; · field_simp [ha.ne'] at h; field_simp [hden]; linarith
  · rw [h]; field_simp [hden]; ring

/-- Capped reverse-sampling step count `\min(t_{\max}, m)`. -/
def cappedStepSelection (t_max m : ℕ) : ℕ := min t_max m

@[simp] theorem cappedStepSelection_def (t_max m : ℕ) : cappedStepSelection t_max m = min t_max m
  := rfl
theorem cappedStepSelection_le_left (t_max m : ℕ) : cappedStepSelection t_max m ≤ t_max :=
  min_le_left t_max m

theorem cappedStepSelection_le_right (t_max m : ℕ) : cappedStepSelection t_max m ≤ m :=
  min_le_right t_max m

/-! ### Variational upper bound and finite-horizon ELBO telescoping -/
private lemma klDiv_withDensity_eq_integral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SigmaFinite ν] {f g : α → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_pos : ∀ x, 0 < f x) (hg_pos : ∀ x, 0 < g x)
    (hμ_prob : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hρ_prob : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (g x))) :
    (InformationTheory.klDiv (ν.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ν.withDensity fun x ↦ ENNReal.ofReal (g x))).toReal =
      ∫ x, Real.log (f x / g x) ∂(ν.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  let μ := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ρ := ν.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hac₂ : ν ≪ ρ := Measure.AbsolutelyContinuous.mk fun s hs hρs ↦ by
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hg_meas.ennreal_ofReal] at hρs
    change ∀ᵐ x ∂(ν.restrict s), ENNReal.ofReal (g x) = 0 at hρs; rw [ae_iff] at hρs
    have huniv : ({a | ¬ENNReal.ofReal (g a) = 0} : Set α) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun a ↦ (ENNReal.ofReal_pos.mpr (hg_pos a)).ne'
    rw [huniv, Measure.restrict_apply_univ] at hρs; exact hρs
  have hac : μ ≪ ρ := (withDensity_absolutelyContinuous _ _).trans hac₂
  have hdiv : μ.rnDeriv ρ =ᵐ[ν] fun x ↦ μ.rnDeriv ν x / ρ.rnDeriv ν x :=
    hac₂.ae_le (Measure.rnDeriv_eq_div
      (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _))
  have hllr : MeasureTheory.llr μ ρ =ᵐ[μ] fun x ↦ Real.log (f x / g x) := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [hdiv, Measure.rnDeriv_withDensity ν hf_meas.ennreal_ofReal,
      Measure.rnDeriv_withDensity ν hg_meas.ennreal_ofReal] with x hx h₁ h₂
    rw [MeasureTheory.llr, hx, h₁, h₂, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (hf_pos x).le, ENNReal.toReal_ofReal (hg_pos x).le]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr]

/-- Variational upper bound (ELBO) on expected negative log-likelihood: nonnegativity of
Kullback–Leibler divergence implies that the expected marginal negative log-likelihood is
bounded above by the joint variational expectation. -/
theorem variational_nll_le_elbo {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure Z} [SigmaFinite ν] (q₀ : Measure X) [IsProbabilityMeasure q₀]
    (q : Kernel X Z) [IsMarkovKernel q] (qDens pJointDens : X → Z → ℝ)
    (hq_meas : ∀ x₀, Measurable (qDens x₀)) (hp_meas : ∀ x₀, Measurable (pJointDens x₀))
    (hq_eq : ∀ x₀, q x₀ = ν.withDensity fun z ↦ ENNReal.ofReal (qDens x₀ z))
    (hq_pos : ∀ x₀ z, 0 < qDens x₀ z) (hp_pos : ∀ x₀ z, 0 < pJointDens x₀ z)
    (hp_int : ∀ x₀, Integrable (pJointDens x₀) ν) (hp_marg_pos : ∀ x₀, 0 < ∫ z, pJointDens x₀ z ∂ν)
    (h_nll_int : Integrable (fun x₀ ↦ -Real.log (∫ z, pJointDens x₀ z ∂ν)) q₀)
    (h_elbo_int : Integrable
      (fun p : X × Z ↦ -Real.log (pJointDens p.1 p.2 / qDens p.1 p.2)) (q₀ ⊗ₘ q)) :
    (∫ x₀, -Real.log (∫ z, pJointDens x₀ z ∂ν) ∂q₀) ≤
      ∫ p : X × Z, -Real.log (pJointDens p.1 p.2 / qDens p.1 p.2) ∂(q₀ ⊗ₘ q) := by
  rw [Measure.integral_compProd h_elbo_int]
  refine integral_mono_ae h_nll_int h_elbo_int.integral_compProd ?_
  filter_upwards [((Measure.integrable_compProd_iff h_elbo_int.aestronglyMeasurable).mp
    h_elbo_int).1] with x₀ hx₀_int
  set mX₀ : ℝ := ∫ z, pJointDens x₀ z ∂ν; have hmX₀ : 0 < mX₀ := hp_marg_pos x₀
  let pPostDens : Z → ℝ := fun z ↦ pJointDens x₀ z / mX₀
  have hpPost_pos : ∀ z, 0 < pPostDens z := fun z ↦ div_pos (hp_pos x₀ z) hmX₀
  let ρ : Measure Z := ν.withDensity fun z ↦ ENNReal.ofReal (pPostDens z)
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((hp_int x₀).div_const mX₀)
        (ae_of_all _ fun z ↦ (hpPost_pos z).le)]
    simp [integral_div, mX₀, hmX₀.ne']⟩
  have hq_prob : IsProbabilityMeasure (ν.withDensity fun z ↦ ENNReal.ofReal (qDens x₀ z)) := by
    rw [← hq_eq x₀]; infer_instance
  have hlog_eq : (fun z ↦ Real.log (qDens x₀ z / pPostDens z)) =
      fun z ↦ -Real.log (pJointDens x₀ z / qDens x₀ z) + Real.log mX₀ := funext fun z ↦ by
    have hq_z := hq_pos x₀ z; have hp_z := hp_pos x₀ z
    rw [show qDens x₀ z / pPostDens z = (pJointDens x₀ z / qDens x₀ z)⁻¹ * mX₀ by
      dsimp only [pPostDens]; field_simp [hq_z.ne', hp_z.ne', hmX₀.ne'],
      Real.log_mul (inv_pos.mpr (div_pos hp_z hq_z)).ne' hmX₀.ne', Real.log_inv]
  have hkl_nonneg : 0 ≤ (InformationTheory.klDiv
      (ν.withDensity fun z ↦ ENNReal.ofReal (qDens x₀ z)) ρ).toReal := ENNReal.toReal_nonneg
  rw [klDiv_withDensity_eq_integral (hq_meas x₀) ((hp_meas x₀).div_const mX₀) (hq_pos x₀)
    hpPost_pos hq_prob hρ_prob, ← hq_eq x₀, hlog_eq,
    integral_add hx₀_int (integrable_const (Real.log mX₀)), integral_const,
    probReal_univ, one_smul] at hkl_nonneg
  linarith

/-- Recursive finite-horizon Markov chain trajectory space `S^m` for `m` forward steps. -/
@[reducible] def ChainPath (S : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1} | m + 1 => ChainPath S m × S

instance instMeasurableSpaceChainPath {S : Type u} [MeasurableSpace S] :
    ∀ m : ℕ, MeasurableSpace (ChainPath S m)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{u + 1})
  | m + 1 => @Prod.instMeasurableSpace _ S (instMeasurableSpaceChainPath m) _

/-- Terminal state `\mathbf{x}_m` of a trajectory in `ChainPath S m` starting from `x₀`. -/
def chainLast {S : Type u} (x₀ : S) : {m : ℕ} → ChainPath S m → S | 0, _ => x₀ | _ + 1, p => p.2

@[simp] theorem chainLast_zero {S : Type u} (x₀ : S) (p : ChainPath S 0) :
    chainLast x₀ p = x₀ := rfl
@[simp] theorem chainLast_succ {S : Type u} (x₀ : S) {m : ℕ} (p : ChainPath S (m + 1)) :
    chainLast x₀ p = p.2 := rfl

@[fun_prop] theorem measurable_chainLast {S : Type u} [MeasurableSpace S] (x₀ : S) :
    ∀ m : ℕ, Measurable (chainLast x₀ (m := m)) | 0 => measurable_const | _ + 1 => measurable_snd

/-- State `\mathbf{x}_t` at step `t` along a trajectory in `ChainPath S m` starting at `x₀`. -/
def chainAt {S : Type u} (x₀ : S) : {m : ℕ} → ChainPath S m → ℕ → S
  | 0, _, _ => x₀ | m + 1, p, t => if t = m + 1 then p.2 else chainAt x₀ p.1 t

@[simp] theorem chainAt_zero {S : Type u} (x₀ : S) : ∀ {m : ℕ} (p : ChainPath S m), chainAt x₀ p 0
  = x₀
  | 0, _ => rfl
  | m + 1, p => by
    change (if (0 : ℕ) = m + 1 then p.2 else chainAt x₀ p.1 0) = x₀
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.zero_ne_add_one m), chainAt_zero x₀ p.1]

@[simp] theorem chainAt_self {S : Type u} (x₀ : S) : ∀ {m : ℕ} (p : ChainPath S m), chainAt x₀ p m
  = chainLast x₀ p
  | 0, _ => rfl
  | m + 1, p => by
    change (if m + 1 = m + 1 then p.2 else chainAt x₀ p.1 (m + 1)) = p.2
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

theorem chainAt_succ_of_le {S : Type u} (x₀ : S) {m t : ℕ} (ht : t ≤ m) (p : ChainPath S (m + 1)) :
    chainAt x₀ p t = chainAt x₀ p.1 t := by
  change (if t = m + 1 then p.2 else chainAt x₀ p.1 t) = chainAt x₀ p.1 t
  rw [ite_eq_right_iff.mpr fun _ ↦ by omega]

@[fun_prop] theorem measurable_chainAt {S : Type u} [MeasurableSpace S] (x₀ : S) :
    ∀ (m t : ℕ), Measurable (fun p : ChainPath S m ↦ chainAt x₀ p t)
  | 0, _ => measurable_const
  | m + 1, t => by
    change Measurable fun p : ChainPath S (m + 1) ↦ if t = m + 1 then p.2 else chainAt x₀ p.1 t
    by_cases ht : t = m + 1
    · simp only [ht, ↓reduceIte]; exact measurable_snd
    · simp only [ht, ↓reduceIte]; exact (measurable_chainAt x₀ m t).comp measurable_fst

/-- Forward marginal state distribution at step `t` generated by a Markov transition kernel
sequence `qStep` starting from `x₀`. -/
def markovChainMarginal {S : Type*} [MeasurableSpace S] (qStep : ℕ → Kernel S S) (x₀ : S) :
    ℕ → Measure S
  | 0 => Measure.dirac x₀ | t + 1 => (markovChainMarginal qStep x₀ t).bind (qStep (t + 1))

@[simp] theorem markovChainMarginal_zero {S : Type*} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) (x₀ : S) : markovChainMarginal qStep x₀ 0 = Measure.dirac x₀ := rfl
@[simp] theorem markovChainMarginal_succ {S : Type*} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) (x₀ : S) (t : ℕ) :
    markovChainMarginal qStep x₀ (t + 1) = (markovChainMarginal qStep x₀ t).bind (qStep (t + 1))
      := rfl

instance instIsProbabilityMeasureMarkovChainMarginal {S : Type*} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) [∀ t, IsMarkovKernel (qStep t)] (x₀ : S) (t : ℕ) :
    IsProbabilityMeasure (markovChainMarginal qStep x₀ t) := by
  induction t with
  | zero => rw [markovChainMarginal_zero]; infer_instance
  | succ t _ => rw [markovChainMarginal_succ]; infer_instance

/-- One-step trajectory transition kernel extending `ChainPath S m` by one Markov transition. -/
def pathStepKernel {S : Type u} [MeasurableSpace S] (qStep : ℕ → Kernel S S) (x₀ : S) (m : ℕ) :
    Kernel (ChainPath S m) S where
  toFun p := qStep (m + 1) (chainLast x₀ p)
  measurable' := (qStep (m + 1)).measurable.comp (measurable_chainLast x₀ m)

instance instIsMarkovKernelPathStepKernel {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) [∀ t, IsMarkovKernel (qStep t)] (x₀ : S) (m : ℕ) :
    IsMarkovKernel (pathStepKernel qStep x₀ m) where
  isProbabilityMeasure p := by
    change IsProbabilityMeasure (qStep (m + 1) (chainLast x₀ p)); infer_instance

/-- Joint forward trajectory measure `q(\mathbf{x}_{1:m} \mid \mathbf{x}_0)` on `ChainPath S m`
induced by Markov transition kernels `qStep`. -/
def forwardPathMeasure {S : Type u} [MeasurableSpace S] (qStep : ℕ → Kernel S S) (x₀ : S) :
    (m : ℕ) → Measure (ChainPath S m)
  | 0 => Measure.dirac PUnit.unit | m + 1 => (forwardPathMeasure qStep x₀ m) ⊗ₘ pathStepKernel
    qStep x₀ m

@[simp] theorem forwardPathMeasure_zero {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) (x₀ : S) :
    forwardPathMeasure qStep x₀ 0 = Measure.dirac PUnit.unit := rfl
@[simp] theorem forwardPathMeasure_succ {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) (x₀ : S) (m : ℕ) :
    forwardPathMeasure qStep x₀ (m + 1) =
      (forwardPathMeasure qStep x₀ m) ⊗ₘ pathStepKernel qStep x₀ m := rfl

instance instIsProbabilityMeasureForwardPathMeasure {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) [∀ t, IsMarkovKernel (qStep t)] (x₀ : S) (m : ℕ) :
    IsProbabilityMeasure (forwardPathMeasure qStep x₀ m) := by
  induction m with
  | zero => rw [forwardPathMeasure_zero qStep x₀]; infer_instance
  | succ m _ => rw [forwardPathMeasure_succ]; infer_instance
private lemma map_compProd_fst_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {g : α → γ} (hg : Measurable g) : (μ ⊗ₘ κ).map (fun p : α × β ↦ g p.1) = μ.map g := by
  classical
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.compProd_apply (hs.preimage measurable_fst)]
    have h : (fun a ↦ (κ a) (Prod.mk a ⁻¹' (Prod.fst ⁻¹' s))) = s.indicator 1 := funext fun a ↦ by
      have hpre : (Prod.mk a ⁻¹' (Prod.fst ⁻¹' s) : Set β) = if a ∈ s then Set.univ else ∅ := by
        by_cases ha : a ∈ s <;> ext b <;> simp [ha]
      rw [hpre]; by_cases ha : a ∈ s <;> simp [ha]
    rw [h, lintegral_indicator_one hs]
  change (μ ⊗ₘ κ).map (g ∘ Prod.fst) = μ.map g; rw [← Measure.map_map hg measurable_fst, hfst]
private lemma forwardPathMeasure_map_chainLast {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) [∀ t, IsMarkovKernel (qStep t)] (x₀ : S) :
    ∀ m : ℕ, (forwardPathMeasure qStep x₀ m).map (chainLast x₀) = markovChainMarginal qStep x₀ m
  | 0 => by
    ext s hs; rw [forwardPathMeasure_zero, markovChainMarginal_zero,
      Measure.map_apply (measurable_chainLast x₀ 0) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurable_chainLast x₀ 0 hs)]; rfl
  | m + 1 => by
    rw [forwardPathMeasure_succ, markovChainMarginal_succ, ← forwardPathMeasure_map_chainLast
      qStep x₀ m]
    ext s hs; rw [Measure.map_apply (measurable_chainLast x₀ (m + 1)) hs,
      Measure.compProd_apply (hs.preimage (measurable_chainLast x₀ (m + 1))),
      Measure.bind_apply hs (qStep (m + 1)).aemeasurable,
      lintegral_map ((qStep (m + 1)).measurable_coe hs) (measurable_chainLast x₀ m)]; rfl
private lemma forwardPathMeasure_map_chainAt {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) [∀ t, IsMarkovKernel (qStep t)] (x₀ : S) : ∀ {t m : ℕ}, t ≤ m →
      (forwardPathMeasure qStep x₀ m).map (fun p ↦ chainAt x₀ p t) = markovChainMarginal qStep x₀ t
  | t, 0, ht => by
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht; ext s hs
    rw [forwardPathMeasure_zero, markovChainMarginal_zero,
      Measure.map_apply (measurable_chainAt x₀ 0 0) hs, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (measurable_chainAt x₀ 0 0 hs)]; rfl
  | t, m + 1, ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [show (fun p : ChainPath S (m + 1) ↦ chainAt x₀ p (m + 1)) = chainLast x₀ from
        funext fun p ↦ chainAt_self x₀ p]
      exact forwardPathMeasure_map_chainLast qStep x₀ (m + 1)
    · have hle : t ≤ m := Nat.lt_succ_iff.mp hlt
      rw [forwardPathMeasure_succ, show (fun p : ChainPath S (m + 1) ↦ chainAt x₀ p t) =
          fun p ↦ chainAt x₀ p.1 t from funext fun p ↦ chainAt_succ_of_le x₀ hle p,
        map_compProd_fst_comp _ _ (measurable_chainAt x₀ m t)]
      exact forwardPathMeasure_map_chainAt qStep x₀ hle
private lemma forwardPathMeasure_map_pair {S : Type u} [MeasurableSpace S]
    (qStep : ℕ → Kernel S S) [∀ t, IsMarkovKernel (qStep t)] (x₀ : S) :
    ∀ {t m : ℕ}, 1 ≤ t → t ≤ m →
      (forwardPathMeasure qStep x₀ m).map (fun p ↦ (chainAt x₀ p (t - 1), chainAt x₀ p t)) =
        (markovChainMarginal qStep x₀ (t - 1)) ⊗ₘ (qStep t)
  | t, 0, ht1, ht0 => by omega
  | t, m + 1, ht1, ht => by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [Nat.add_sub_cancel]
      have hfn : (fun p : ChainPath S (m + 1) ↦ (chainAt x₀ p m, chainAt x₀ p (m + 1))) =
          fun p ↦ (chainLast x₀ p.1, p.2) := funext fun p ↦ by
        rw [chainAt_succ_of_le x₀ le_rfl p, chainAt_self x₀ p.1, chainAt_self x₀ p, chainLast_succ]
      rw [forwardPathMeasure_succ, hfn, ← forwardPathMeasure_map_chainLast qStep x₀ m]; ext s hs
      have hmeas : Measurable (fun p : ChainPath S (m + 1) ↦ (chainLast x₀ p.1, p.2)) :=
        ((measurable_chainLast x₀ m).comp measurable_fst).prodMk measurable_snd
      rw [Measure.map_apply hmeas hs, Measure.compProd_apply (hs.preimage hmeas),
        Measure.compProd_apply hs,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_chainLast x₀ m)]; rfl
    · have hle : t ≤ m := Nat.lt_succ_iff.mp hlt
      have hfn : (fun p : ChainPath S (m + 1) ↦ (chainAt x₀ p (t - 1), chainAt x₀ p t)) =
          fun p ↦ (chainAt x₀ p.1 (t - 1), chainAt x₀ p.1 t) := funext fun p ↦ by
        rw [chainAt_succ_of_le x₀ (by omega) p, chainAt_succ_of_le x₀ hle p]
      rw [forwardPathMeasure_succ, hfn, map_compProd_fst_comp _ _
        ((measurable_chainAt x₀ m (t - 1)).prodMk (measurable_chainAt x₀ m t))]
      exact forwardPathMeasure_map_pair qStep x₀ ht1 hle
private lemma lintegral_compProd_withDensity_eq {S : Type*} [MeasurableSpace S]
    {ν μ : Measure S} {κ : Kernel S S}
    [IsSFiniteKernel κ] {f : S → ℝ} {k : S → S → ℝ} (hf_meas : Measurable f)
    (hk_meas : Measurable (Function.uncurry k)) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = ν.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hκ : ∀ x, κ x = ν.withDensity fun y ↦ ENNReal.ofReal (k x y))
    {s : Set (S × S)} (hs : MeasurableSet s) : (∫⁻ a, (κ a) (Prod.mk a ⁻¹' s) ∂μ) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x * k x y) * s.indicator 1 (x, y) ∂ν ∂ν := by
  rw [hμ, lintegral_withDensity_eq_lintegral_mul₀ hf_meas.ennreal_ofReal.aemeasurable
    (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Pi.mul_apply]
  have hsx : MeasurableSet (Prod.mk x ⁻¹' s) :=
    (measurable_const : Measurable fun _ : S ↦ x).prodMk measurable_id hs
  have hind_meas : Measurable ((Prod.mk x ⁻¹' s).indicator (1 : S → ℝ≥0∞)) :=
    Measurable.indicator (measurable_const : Measurable fun _ : S ↦ (1 : ℝ≥0∞)) hsx
  have hkx_meas : Measurable (fun y : S ↦ ENNReal.ofReal (k x y)) :=
    (hk_meas.comp ((measurable_const : Measurable fun _ : S ↦ x).prodMk
      measurable_id)).ennreal_ofReal
  rw [← lintegral_indicator_one (s := Prod.mk x ⁻¹' s) hsx, hκ x,
    lintegral_withDensity_eq_lintegral_mul₀ hkx_meas.aemeasurable hind_meas.aemeasurable,
    ← lintegral_const_mul _ (hkx_meas.mul hind_meas)]
  refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hind : (Prod.mk x ⁻¹' s).indicator (1 : S → ℝ≥0∞) y = s.indicator 1 (x, y) := by
    by_cases hxy : (x, y) ∈ s <;> simp [hxy]
  dsimp only [Pi.mul_apply]; rw [← mul_assoc, ← ENNReal.ofReal_mul (hf_nonneg x), hind]
private lemma compProd_withDensity_eq_map_swap {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [SigmaFinite ν] {μ₁ μ₂ : Measure S} [SFinite μ₁] [SFinite μ₂]
    {κ₁ κ₂ : Kernel S S} [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] {f₁ f₂ : S → ℝ}
    {k₁ k₂ : S → S → ℝ} (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hk₁_meas : Measurable (Function.uncurry k₁)) (hk₂_meas : Measurable (Function.uncurry k₂))
    (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) (hf₂_nonneg : ∀ y, 0 ≤ f₂ y)
    (hμ₁ : μ₁ = ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (hμ₂ : μ₂ = ν.withDensity fun y ↦ ENNReal.ofReal (f₂ y))
    (hκ₁ : ∀ x, κ₁ x = ν.withDensity fun y ↦ ENNReal.ofReal (k₁ x y))
    (hκ₂ : ∀ y, κ₂ y = ν.withDensity fun x ↦ ENNReal.ofReal (k₂ y x))
    (hBayes : ∀ x y, f₁ x * k₁ x y = f₂ y * k₂ y x) : μ₁ ⊗ₘ κ₁ = (μ₂ ⊗ₘ κ₂).map Prod.swap := by
  ext s hs; rw [Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (hs.preimage measurable_swap),
    lintegral_compProd_withDensity_eq hf₁_meas hk₁_meas hf₁_nonneg hμ₁ hκ₁ hs,
    lintegral_compProd_withDensity_eq hf₂_meas hk₂_meas hf₂_nonneg hμ₂ hκ₂ (hs.preimage
      measurable_swap)]
  have hind : ∀ x y : S, (Prod.swap ⁻¹' s).indicator (1 : S × S → ℝ≥0∞) (y, x) =
      s.indicator 1 (x, y) := fun x y ↦ by by_cases hxy : (x, y) ∈ s <;> simp [hxy]
  simp_rw [hind, ← hBayes]
  refine (lintegral_lintegral_swap (f := fun y x ↦
    ENNReal.ofReal (f₁ x * k₁ x y) * s.indicator 1 (x, y)) ?_).symm
  exact (((hf₁_meas.comp measurable_snd).mul (hk₁_meas.comp measurable_swap)).ennreal_ofReal.mul
    ((Measurable.indicator measurable_const hs).comp measurable_swap)).aemeasurable
private lemma integral_klDiv_kernel_withDensity {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [SigmaFinite ν] (μ : Measure S) [IsProbabilityMeasure μ]
    (κ₁ κ₂ : Kernel S S) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {k₁ k₂ : S → S → ℝ}
    (hk₁_meas : Measurable (Function.uncurry k₁)) (hk₂_meas : Measurable (Function.uncurry k₂))
    (hk₁_pos : ∀ x y, 0 < k₁ x y) (hk₂_pos : ∀ x y, 0 < k₂ x y)
    (hκ₁ : ∀ x, κ₁ x = ν.withDensity fun y ↦ ENNReal.ofReal (k₁ x y))
    (hκ₂ : ∀ x, κ₂ x = ν.withDensity fun y ↦ ENNReal.ofReal (k₂ x y))
    (hint : Integrable (fun p : S × S ↦ Real.log (k₁ p.1 p.2 / k₂ p.1 p.2)) (μ ⊗ₘ κ₁)) :
    (∫ x, (InformationTheory.klDiv (κ₁ x) (κ₂ x)).toReal ∂μ) =
      ∫ p : S × S, Real.log (k₁ p.1 p.2 / k₂ p.1 p.2) ∂(μ ⊗ₘ κ₁) := by
  rw [Measure.integral_compProd hint]; refine integral_congr_ae ?_
  filter_upwards [((Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint).1] with x hx
  have h1 : IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (k₁ x y)) := by
    rw [← hκ₁ x]; infer_instance
  have h2 : IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (k₂ x y)) := by
    rw [← hκ₂ x]; infer_instance
  rw [hκ₁ x, hκ₂ x]
  exact klDiv_withDensity_eq_integral (hk₁_meas.comp (measurable_const.prodMk measurable_id))
    (hk₂_meas.comp (measurable_const.prodMk measurable_id)) (hk₁_pos x) (hk₂_pos x) h1 h2
private lemma integral_klDiv_compProd_swap {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [SigmaFinite ν] (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (κ₁ κ₂ pStep : Kernel S S) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] [IsMarkovKernel pStep] {f₁ f₂ : S → ℝ} {k₁ k₂ pDens : S → S → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hk₁_meas : Measurable (Function.uncurry k₁)) (hk₂_meas : Measurable (Function.uncurry k₂))
    (hp_meas : Measurable (Function.uncurry pDens))
    (hf₁_pos : ∀ x, 0 < f₁ x) (hf₂_pos : ∀ y, 0 < f₂ y)
    (hk₂_pos : ∀ x y, 0 < k₂ x y) (hp_pos : ∀ x y, 0 < pDens x y)
    (hμ₁ : μ₁ = ν.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
    (hμ₂ : μ₂ = ν.withDensity fun y ↦ ENNReal.ofReal (f₂ y))
    (hκ₁ : ∀ x, κ₁ x = ν.withDensity fun y ↦ ENNReal.ofReal (k₁ x y))
    (hκ₂ : ∀ y, κ₂ y = ν.withDensity fun x ↦ ENNReal.ofReal (k₂ y x))
    (hp : ∀ x, pStep x = ν.withDensity fun y ↦ ENNReal.ofReal (pDens x y))
    (hBayes : ∀ x y, f₁ x * k₁ x y = f₂ y * k₂ y x)
    (hint : Integrable (fun p : S × S ↦ Real.log (k₂ p.2 p.1 / pDens p.2 p.1)) (μ₁ ⊗ₘ κ₁)) :
    (∫ p : S × S, Real.log (k₂ p.2 p.1 / pDens p.2 p.1) ∂(μ₁ ⊗ₘ κ₁)) =
      ∫ x, (InformationTheory.klDiv (κ₂ x) (pStep x)).toReal ∂μ₂ := by
  have hmeas : Measurable (fun p : S × S ↦ Real.log (k₂ p.2 p.1 / pDens p.2 p.1)) :=
    ((hk₂_meas.comp measurable_swap).div (hp_meas.comp measurable_swap)).log
  have hswap : μ₁ ⊗ₘ κ₁ = (μ₂ ⊗ₘ κ₂).map Prod.swap := compProd_withDensity_eq_map_swap
    hf₁_meas hf₂_meas hk₁_meas hk₂_meas (fun x ↦ (hf₁_pos x).le) (fun y ↦ (hf₂_pos y).le)
    hμ₁ hμ₂ hκ₁ hκ₂ hBayes
  have hint_swap : Integrable (fun p : S × S ↦ Real.log (k₂ p.1 p.2 / pDens p.1 p.2))
      (μ₂ ⊗ₘ κ₂) := (integrable_map_measure hmeas.aestronglyMeasurable
    measurable_swap.aemeasurable).mp (hswap ▸ hint)
  rw [hswap, integral_map measurable_swap.aemeasurable hmeas.aestronglyMeasurable]
  exact (integral_klDiv_kernel_withDensity μ₂ κ₂ pStep hk₂_meas hp_meas
    hk₂_pos hp_pos hκ₂ hp hint_swap).symm
private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (h : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {f : ι → α → ℝ} (h : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (h a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

private lemma prod_Icc_qStepDens_eq {S : Type*} (x : ℕ → S)
    (qStepDens qPostDens : ℕ → S → S → ℝ) (qMargDens : ℕ → S → ℝ)
    (h1 : ∀ x₁, qMargDens 1 x₁ = qStepDens 1 (x 0) x₁)
    (hBayes : ∀ {t}, 2 ≤ t → qMargDens (t - 1) (x (t - 1)) * qStepDens t (x (t - 1)) (x t) =
      qMargDens t (x t) * qPostDens t (x t) (x (t - 1))) :
    ∀ {m : ℕ}, 1 ≤ m → (∏ t ∈ Finset.Icc 1 m, qStepDens t (x (t - 1)) (x t)) =
      qMargDens m (x m) * ∏ t ∈ Finset.Icc 2 m, qPostDens t (x t) (x (t - 1))
  | 0, hm => by omega
  | 1, _ => by simp [h1 (x 1)]
  | m + 2, _ => by
    have ih := prod_Icc_qStepDens_eq x qStepDens qPostDens qMargDens h1 hBayes (by omega : 1 ≤ m +
      1)
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 2),
      Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 2), ih]
    have hb := hBayes (by omega : 2 ≤ m + 2); simp only [Nat.succ_sub_one] at hb
    calc (qMargDens (m + 1) (x (m + 1)) *
            ∏ t ∈ Finset.Icc 2 (m + 1), qPostDens t (x t) (x (t - 1))) *
          qStepDens (m + 2) (x (m + 1)) (x (m + 2))
        = (qMargDens (m + 1) (x (m + 1)) * qStepDens (m + 2) (x (m + 1)) (x (m + 2))) *
          ∏ t ∈ Finset.Icc 2 (m + 1), qPostDens t (x t) (x (t - 1)) := by ring
      _ = qMargDens (m + 2) (x (m + 2)) *
          ((∏ t ∈ Finset.Icc 2 (m + 1), qPostDens t (x t) (x (t - 1))) *
            qPostDens (m + 2) (x (m + 2)) (x (m + 1))) := by rw [hb]; ring
private lemma neg_log_elbo_integrand_eq {S : Type u} (x₀ : S) {m : ℕ} (hm : 1 ≤ m)
    (qYDens pYDens : S → ℝ) (qMargDens : ℕ → S → ℝ) (pInitDens : S → S → ℝ)
    (qStepDens qPostDens pStepDens : ℕ → S → S → ℝ)
    (hqY_pos : ∀ y, 0 < qYDens y) (hpY_pos : ∀ y, 0 < pYDens y)
    (hqMarg_pos : ∀ t x, 0 < qMargDens t x) (hqPost_pos : ∀ t x y, 0 < qPostDens t x y)
    (hpInit_pos : ∀ y x, 0 < pInitDens y x) (hpStep_pos : ∀ t x y, 0 < pStepDens t x y)
    (hqMarg_one : ∀ x₁, qMargDens 1 x₁ = qStepDens 1 x₀ x₁)
    (hBayes : ∀ {t}, 2 ≤ t → ∀ x_prev x_curr,
      qMargDens (t - 1) x_prev * qStepDens t x_prev x_curr =
        qMargDens t x_curr * qPostDens t x_curr x_prev) (z : ChainPath S m × S) :
    -Real.log ((pYDens z.2 * pInitDens z.2 (chainAt x₀ z.1 m) *
          (∏ t ∈ Finset.Icc 2 m, pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) *
          pStepDens 1 (chainAt x₀ z.1 1) x₀) /
        (qYDens z.2 * ∏ t ∈ Finset.Icc 1 m, qStepDens t (chainAt x₀ z.1 (t - 1)) (chainAt x₀ z.1
          t))) =
      Real.log (qYDens z.2 / pYDens z.2) + (-Real.log (pStepDens 1 (chainAt x₀ z.1 1) x₀)) +
        Real.log (qMargDens m (chainAt x₀ z.1 m) / pInitDens z.2 (chainAt x₀ z.1 m)) +
        ∑ t ∈ Finset.Icc 2 m, Real.log
          (qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)) /
            pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) := by
  have htele := prod_Icc_qStepDens_eq (chainAt x₀ z.1) qStepDens qPostDens qMargDens
    (fun x₁ ↦ by simp [chainAt_zero, hqMarg_one x₁])
    (fun {t} ht ↦ hBayes ht (chainAt x₀ z.1 (t - 1)) (chainAt x₀ z.1 t)) hm
  have h1 := (hpY_pos z.2).ne'; have h2 := (hpInit_pos z.2 (chainAt x₀ z.1 m)).ne'
  have h3 : (∏ t ∈ Finset.Icc 2 m, pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hpStep_pos t _ _).ne'
  have h4 := (hpStep_pos 1 (chainAt x₀ z.1 1) x₀).ne'; have h5 := (hqY_pos z.2).ne'
  have h6 := (hqMarg_pos m (chainAt x₀ z.1 m)).ne'
  have h7 : (∏ t ∈ Finset.Icc 2 m, qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ (hqPost_pos t _ _).ne'
  have hdiv_prod :
      (∏ t ∈ Finset.Icc 2 m, qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) /
        (∏ t ∈ Finset.Icc 2 m, pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) =
      ∏ t ∈ Finset.Icc 2 m, (qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)) /
        pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) := (Finset.prod_div_distrib
    (fun t ↦ qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)))
    (fun t ↦ pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)))).symm
  have hratio : ((pYDens z.2 * pInitDens z.2 (chainAt x₀ z.1 m) *
        (∏ t ∈ Finset.Icc 2 m, pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) *
        pStepDens 1 (chainAt x₀ z.1 1) x₀) /
      (qYDens z.2 * ∏ t ∈ Finset.Icc 1 m, qStepDens t (chainAt x₀ z.1 (t - 1)) (chainAt x₀ z.1
        t)))⁻¹ = (qYDens z.2 / pYDens z.2) * (pStepDens 1 (chainAt x₀ z.1 1) x₀)⁻¹ *
        (qMargDens m (chainAt x₀ z.1 m) / pInitDens z.2 (chainAt x₀ z.1 m)) *
        ∏ t ∈ Finset.Icc 2 m, (qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)) /
          pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) := by
    rw [htele, inv_div, ← hdiv_prod]; field_simp [h1, h2, h3, h4, h5, h6, h7]
  rw [← Real.log_inv, hratio]
  have ha := div_ne_zero h5 h1; have hb := inv_ne_zero h4; have hc := div_ne_zero h6 h2
  have hd : (∏ t ∈ Finset.Icc 2 m, qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)) /
      pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ div_ne_zero (hqPost_pos t _ _).ne' (hpStep_pos t _ _).ne'
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd, Real.log_mul (mul_ne_zero ha hb) hc,
    Real.log_mul ha hb, Real.log_inv,
    Real.log_prod fun t _ ↦ div_ne_zero (hqPost_pos t _ _).ne' (hpStep_pos t _ _).ne']

/-- Exact finite-horizon Markov chain ELBO decomposition for `1 ≤ m`: the joint variational
upper bound splits into `L_y + L_0 + L_m + ∑ t ∈ Finset.Icc 2 m, L_{t-1}`, summing over
`t ∈ Finset.Icc 2 m` after `L_0` is separated out. -/
theorem elbo_telescoping_decomposition {S : Type u} [MeasurableSpace S]
    {ν : Measure S} [SigmaFinite ν] (x₀ : S) {m : ℕ} (hm : 1 ≤ m)
    (qY : Measure S) [IsProbabilityMeasure qY] (qStep qPost : ℕ → Kernel S S)
    [∀ t, IsMarkovKernel (qStep t)] [∀ t, IsMarkovKernel (qPost t)] (pY : Measure S)
    [IsProbabilityMeasure pY] (pInit : Kernel S S) [IsMarkovKernel pInit] (pStep : ℕ → Kernel S S)
    [∀ t, IsMarkovKernel (pStep t)] (qYDens pYDens : S → ℝ) (qMargDens : ℕ → S → ℝ)
    (pInitDens : S → S → ℝ) (qStepDens qPostDens pStepDens : ℕ → S → S → ℝ)
    (hqY_meas : Measurable qYDens) (hpY_meas : Measurable pYDens)
    (hqMarg_meas : ∀ t, Measurable (qMargDens t))
    (hqStep_meas : ∀ t, Measurable (Function.uncurry (qStepDens t)))
    (hqPost_meas : ∀ t, Measurable (Function.uncurry (qPostDens t)))
    (hpInit_meas : Measurable (Function.uncurry pInitDens))
    (hpStep_meas : ∀ t, Measurable (Function.uncurry (pStepDens t)))
    (hqY_pos : ∀ y, 0 < qYDens y) (hpY_pos : ∀ y, 0 < pYDens y)
    (hqMarg_pos : ∀ t x, 0 < qMargDens t x)
    (hqPost_pos : ∀ t x y, 0 < qPostDens t x y) (hpInit_pos : ∀ y x, 0 < pInitDens y x)
    (hpStep_pos : ∀ t x y, 0 < pStepDens t x y)
    (hqY_eq : qY = ν.withDensity fun y ↦ ENNReal.ofReal (qYDens y))
    (hpY_eq : pY = ν.withDensity fun y ↦ ENNReal.ofReal (pYDens y))
    (hqStep_eq : ∀ t x, qStep t x = ν.withDensity fun y ↦ ENNReal.ofReal (qStepDens t x y))
    (hqMarg_eq : ∀ {t}, 1 ≤ t →
      markovChainMarginal qStep x₀ t = ν.withDensity fun x ↦ ENNReal.ofReal (qMargDens t x))
    (hqMarg_one : ∀ x₁, qMargDens 1 x₁ = qStepDens 1 x₀ x₁)
    (hqPost_eq : ∀ t x, qPost t x = ν.withDensity fun y ↦ ENNReal.ofReal (qPostDens t x y))
    (hpInit_eq : ∀ y, pInit y = ν.withDensity fun x ↦ ENNReal.ofReal (pInitDens y x))
    (hpStep_eq : ∀ t x, pStep t x = ν.withDensity fun y ↦ ENNReal.ofReal (pStepDens t x y))
    (hBayes : ∀ {t}, 2 ≤ t → ∀ x_prev x_curr,
      qMargDens (t - 1) x_prev * qStepDens t x_prev x_curr =
        qMargDens t x_curr * qPostDens t x_curr x_prev)
    (h_int_y : Integrable (fun y ↦ Real.log (qYDens y / pYDens y)) qY)
    (h_int_0 : Integrable (fun x₁ ↦ -Real.log (pStepDens 1 x₁ x₀)) (markovChainMarginal qStep x₀ 1))
    (h_int_m : Integrable (fun p : S × S ↦ Real.log (qMargDens m p.1 / pInitDens p.2 p.1))
      ((markovChainMarginal qStep x₀ m).prod qY)) (h_int_step : ∀ t ∈ Finset.Icc 2 m,
      Integrable (fun p : S × S ↦ Real.log (qPostDens t p.2 p.1 / pStepDens t p.2 p.1))
        ((markovChainMarginal qStep x₀ (t - 1)) ⊗ₘ (qStep t))) :
    (∫ z : ChainPath S m × S, -Real.log ((pYDens z.2 * pInitDens z.2 (chainAt x₀ z.1 m) *
          (∏ t ∈ Finset.Icc 2 m, pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1))) *
          pStepDens 1 (chainAt x₀ z.1 1) x₀) /
        (qYDens z.2 * ∏ t ∈ Finset.Icc 1 m, qStepDens t (chainAt x₀ z.1 (t - 1)) (chainAt x₀ z.1
          t)))
        ∂((forwardPathMeasure qStep x₀ m).prod qY)) = (InformationTheory.klDiv qY pY).toReal +
        (∫ x₁, -Real.log (pStepDens 1 x₁ x₀) ∂(markovChainMarginal qStep x₀ 1)) +
        (∫ y_r, (InformationTheory.klDiv (markovChainMarginal qStep x₀ m) (pInit y_r)).toReal ∂qY) +
        ∑ t ∈ Finset.Icc 2 m, ∫ x_t, (InformationTheory.klDiv (qPost t x_t) (pStep t x_t)).toReal
            ∂(markovChainMarginal qStep x₀ t) := by
  let μJoint := (forwardPathMeasure qStep x₀ m).prod qY
  let fY : ChainPath S m × S → ℝ := fun z ↦ Real.log (qYDens z.2 / pYDens z.2)
  let f0 : ChainPath S m × S → ℝ := fun z ↦ -Real.log (pStepDens 1 (chainAt x₀ z.1 1) x₀)
  let fm : ChainPath S m × S → ℝ :=
    fun z ↦ Real.log (qMargDens m (chainAt x₀ z.1 m) / pInitDens z.2 (chainAt x₀ z.1 m))
  let fStep : ℕ → ChainPath S m × S → ℝ := fun t z ↦ Real.log
    (qPostDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)) /
      pStepDens t (chainAt x₀ z.1 t) (chainAt x₀ z.1 (t - 1)))
  have hmap_snd : μJoint.map Prod.snd = qY := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_fst : μJoint.map Prod.fst = forwardPathMeasure qStep x₀ m := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_x1 : μJoint.map (fun z : ChainPath S m × S ↦ chainAt x₀ z.1 1) =
      markovChainMarginal qStep x₀ 1 := by
    change μJoint.map ((fun p : ChainPath S m ↦ chainAt x₀ p 1) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_chainAt x₀ m 1) measurable_fst, hmap_fst,
      forwardPathMeasure_map_chainAt qStep x₀ hm]
  have hmap_xm : μJoint.map (fun z : ChainPath S m × S ↦ (chainAt x₀ z.1 m, z.2)) =
      (markovChainMarginal qStep x₀ m).prod qY := by
    change μJoint.map (Prod.map (fun p : ChainPath S m ↦ chainAt x₀ p m) id) = _
    rw [← Measure.map_prod_map _ _ (measurable_chainAt x₀ m m) measurable_id,
      forwardPathMeasure_map_chainAt qStep x₀ le_rfl, Measure.map_id]
  have hmap_pair : ∀ t ∈ Finset.Icc 2 m, μJoint.map
      (fun z : ChainPath S m × S ↦ (chainAt x₀ z.1 (t - 1), chainAt x₀ z.1 t)) =
      (markovChainMarginal qStep x₀ (t - 1)) ⊗ₘ (qStep t) := fun t ht ↦ by
    change μJoint.map
      ((fun p : ChainPath S m ↦ (chainAt x₀ p (t - 1), chainAt x₀ p t)) ∘ Prod.fst) = _
    rw [← Measure.map_map ((measurable_chainAt x₀ m (t - 1)).prodMk (measurable_chainAt x₀ m t))
      measurable_fst, hmap_fst]
    exact forwardPathMeasure_map_pair qStep x₀
      (by have := (Finset.mem_Icc.mp ht).1; omega) (Finset.mem_Icc.mp ht).2
  have hint_fY : Integrable fY μJoint := (integrable_map_measure
    (hqY_meas.div hpY_meas).log.aestronglyMeasurable measurable_snd.aemeasurable).mp
    (hmap_snd ▸ h_int_y)
  have hint_f0 : Integrable f0 μJoint := (integrable_map_measure ((hpStep_meas 1).comp
    (measurable_id.prodMk measurable_const)).log.neg.aestronglyMeasurable
    ((measurable_chainAt x₀ m 1).comp measurable_fst).aemeasurable).mp (hmap_x1 ▸ h_int_0)
  have hint_fm : Integrable fm μJoint := (integrable_map_measure
    ((hqMarg_meas m |>.comp measurable_fst).div
      (hpInit_meas.comp (measurable_snd.prodMk measurable_fst))).log.aestronglyMeasurable
    (((measurable_chainAt x₀ m m).comp measurable_fst).prodMk measurable_snd).aemeasurable).mp
    (hmap_xm ▸ h_int_m)
  have hint_fStep : ∀ t ∈ Finset.Icc 2 m, Integrable (fStep t) μJoint := fun t ht ↦
    (integrable_map_measure (((hqPost_meas t).comp (measurable_snd.prodMk measurable_fst)).div
      ((hpStep_meas t).comp (measurable_snd.prodMk measurable_fst))).log.aestronglyMeasurable
      (((measurable_chainAt x₀ m (t - 1)).comp measurable_fst).prodMk
        ((measurable_chainAt x₀ m t).comp measurable_fst)).aemeasurable).mp
      (hmap_pair t ht ▸ h_int_step t ht)
  have hint12 : Integrable (fun z ↦ fY z + f0 z) μJoint := hint_fY.add hint_f0
  have hint123 : Integrable (fun z ↦ fY z + f0 z + fm z) μJoint := hint12.add hint_fm
  change (∫ z : ChainPath S m × S, _ ∂μJoint) = _
  simp_rw [neg_log_elbo_integrand_eq x₀ hm qYDens pYDens qMargDens pInitDens qStepDens qPostDens
    pStepDens hqY_pos hpY_pos hqMarg_pos hqPost_pos hpInit_pos hpStep_pos hqMarg_one hBayes]
  rw [integral_add hint123 (integrable_finset_sum_fn hint_fStep), integral_add hint12 hint_fm,
    integral_add hint_fY hint_f0, integral_finset_sum_fn hint_fStep]
  have htermY : (∫ z, fY z ∂μJoint) = (InformationTheory.klDiv qY pY).toReal := by
    have him : (∫ z, fY z ∂μJoint) = ∫ y, Real.log (qYDens y / pYDens y) ∂qY := by
      rw [← hmap_snd]
      exact (integral_map measurable_snd.aemeasurable (hqY_meas.div
        hpY_meas).log.aestronglyMeasurable).symm
    rw [him, hqY_eq, hpY_eq]
    exact (klDiv_withDensity_eq_integral hqY_meas hpY_meas hqY_pos hpY_pos
      (by rw [← hqY_eq]; infer_instance) (by rw [← hpY_eq]; infer_instance)).symm
  have hterm0 : (∫ z, f0 z ∂μJoint) =
      ∫ x₁, -Real.log (pStepDens 1 x₁ x₀) ∂(markovChainMarginal qStep x₀ 1) := by
    rw [← hmap_x1]
    exact (integral_map ((measurable_chainAt x₀ m 1).comp measurable_fst).aemeasurable
      ((hpStep_meas 1).comp (measurable_id.prodMk
        measurable_const)).log.neg.aestronglyMeasurable).symm
  have htermm : (∫ z, fm z ∂μJoint) =
      ∫ y_r, (InformationTheory.klDiv (markovChainMarginal qStep x₀ m) (pInit y_r)).toReal ∂qY := by
    have him : (∫ z, fm z ∂μJoint) = ∫ p : S × S, Real.log (qMargDens m p.1 / pInitDens p.2 p.1)
        ∂((markovChainMarginal qStep x₀ m).prod qY) := by
      rw [← hmap_xm]; exact (integral_map (((measurable_chainAt x₀ m m).comp measurable_fst).prodMk
        measurable_snd).aemeasurable ((hqMarg_meas m |>.comp measurable_fst).div
          (hpInit_meas.comp (measurable_snd.prodMk measurable_fst))).log.aestronglyMeasurable).symm
    have hprod_eq : (markovChainMarginal qStep x₀ m).prod qY =
        (markovChainMarginal qStep x₀ m) ⊗ₘ Kernel.const S qY := Measure.compProd_const.symm
    rw [him, hprod_eq]; simpa only [Kernel.const_apply] using integral_klDiv_compProd_swap (ν := ν)
      (markovChainMarginal qStep x₀ m) qY (Kernel.const S qY)
      (Kernel.const S (markovChainMarginal qStep x₀ m)) pInit (hqMarg_meas m) hqY_meas
      (by fun_prop : Measurable (Function.uncurry fun _ : S ↦ qYDens))
      (by fun_prop : Measurable (Function.uncurry fun _ : S ↦ qMargDens m))
      hpInit_meas (hqMarg_pos m) hqY_pos (fun _ ↦ hqMarg_pos m) hpInit_pos
      (hqMarg_eq hm) hqY_eq (fun _ ↦ hqY_eq) (fun _ ↦ hqMarg_eq hm) hpInit_eq
      (fun x y ↦ mul_comm _ _) (hprod_eq ▸ h_int_m)
  have htermStep : ∀ t ∈ Finset.Icc 2 m, (∫ z, fStep t z ∂μJoint) =
      ∫ x_t, (InformationTheory.klDiv (qPost t x_t) (pStep t x_t)).toReal
        ∂(markovChainMarginal qStep x₀ t) := fun t ht ↦ by
    have ht_b := Finset.mem_Icc.mp ht
    have hmeas : Measurable (fun p : S × S ↦
        Real.log (qPostDens t p.2 p.1 / pStepDens t p.2 p.1)) :=
      (((hqPost_meas t).comp (measurable_snd.prodMk measurable_fst)).div
        ((hpStep_meas t).comp (measurable_snd.prodMk measurable_fst))).log
    have him : (∫ z, fStep t z ∂μJoint) =
        ∫ p : S × S, Real.log (qPostDens t p.2 p.1 / pStepDens t p.2 p.1)
          ∂((markovChainMarginal qStep x₀ (t - 1)) ⊗ₘ (qStep t)) := by
      rw [← hmap_pair t ht]; exact (integral_map (((measurable_chainAt x₀ m (t - 1)).comp
        measurable_fst).prodMk ((measurable_chainAt x₀ m t).comp measurable_fst)).aemeasurable
        hmeas.aestronglyMeasurable).symm
    rw [him]; exact integral_klDiv_compProd_swap (markovChainMarginal qStep x₀ (t - 1))
      (markovChainMarginal qStep x₀ t) (qStep t) (qPost t) (pStep t) (hqMarg_meas (t - 1))
      (hqMarg_meas t) (hqStep_meas t) (hqPost_meas t) (hpStep_meas t) (hqMarg_pos (t - 1))
      (hqMarg_pos t) (hqPost_pos t) (hpStep_pos t)
      (hqMarg_eq (by omega : 1 ≤ t - 1)) (hqMarg_eq (by omega : 1 ≤ t)) (hqStep_eq t)
      (hqPost_eq t) (hpStep_eq t) (hBayes ht_b.1) (h_int_step t ht)
  rw [htermY, hterm0, htermm, Finset.sum_congr rfl htermStep]

/-- True Markov Bayes posterior kernel `q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0)` at
step `t ≥ 1`: point mass `\delta_{\mathbf{x}_0}` at `t = 1` and `qPost t` for `t ≥ 2`. -/
def posteriorAtStep {S : Type*} [MeasurableSpace S] (qPost : ℕ → Kernel S S) (x₀ : S) (t : ℕ) :
    Kernel S S := if t ≤ 1 then Kernel.const S (Measure.dirac x₀) else qPost t

@[simp] theorem posteriorAtStep_apply_one {S : Type*} [MeasurableSpace S] (qPost : ℕ → Kernel S S)
    (x₀ x₁ : S) : posteriorAtStep qPost x₀ 1 x₁ = Measure.dirac x₀ := by simp [posteriorAtStep]

@[simp] theorem posteriorAtStep_apply_of_two_le {S : Type*} [MeasurableSpace S]
    (qPost : ℕ → Kernel S S) (x₀ : S) {t : ℕ} (ht : 2 ≤ t) (x_t : S) :
    posteriorAtStep qPost x₀ t x_t = qPost t x_t := by
  simp [posteriorAtStep, show ¬ t ≤ 1 by omega]

/-- Concrete two-state (`Bool`) Markov chain counterexample at `m = 1` showing that separating out
`L_0 = -\log p_\theta(\mathbf{x}_0 \mid \mathbf{x}_1)` while starting the posterior KL sum at
`t = 1` (`Finset.Icc 1 1`) double-counts `L_0 = \log 2 > 0`. -/
theorem elbo_index_one_counterexample :
    ∃ (qY pY : Measure Bool) (qStep qPost : ℕ → Kernel Bool Bool)
        (pInit : Kernel Bool Bool) (pStep : ℕ → Kernel Bool Bool)
        (qYDens pYDens : Bool → ℝ) (pInitDens : Bool → Bool → ℝ)
        (qStepDens pStepDens : ℕ → Bool → Bool → ℝ),
        let L_y := (InformationTheory.klDiv qY pY).toReal
        let L_0 := ∫ x₁ : Bool, -Real.log (pStepDens 1 x₁ false) ∂(markovChainMarginal qStep false
          1)
        let L_m := ∫ y_r : Bool, (InformationTheory.klDiv
          (markovChainMarginal qStep false 1) (pInit y_r)).toReal ∂qY
        let L_step : ℕ → ℝ := fun t ↦ ∫ x_t : Bool,
          (InformationTheory.klDiv (posteriorAtStep qPost false t x_t) (pStep t x_t)).toReal
          ∂(markovChainMarginal qStep false t)
        let trueELBO := ∫ z : ChainPath Bool 1 × Bool, -Real.log
            ((pYDens z.2 * pInitDens z.2 (chainAt false z.1 1) *
              (∏ t ∈ Finset.Icc 2 1, pStepDens t (chainAt false z.1 t) (chainAt false z.1 (t -
                1))) * pStepDens 1 (chainAt false z.1 1) false) /
            (qYDens z.2 * ∏ t ∈ Finset.Icc 1 1, qStepDens t (chainAt false z.1 (t - 1)) (chainAt
              false z.1 t)))
          ∂((forwardPathMeasure qStep false 1).prod qY)
        0 < L_0 ∧ trueELBO = Real.log 2 ∧
          trueELBO = L_y + L_0 + L_m + ∑ t ∈ Finset.Icc 2 1, L_step t ∧
          L_y + L_0 + L_m + ∑ t ∈ Finset.Icc 1 1, L_step t = 2 * Real.log 2 ∧
          trueELBO < L_y + L_0 + L_m + ∑ t ∈ Finset.Icc 1 1, L_step t := by
  let ν : Measure Bool := Measure.count
  let unif : Measure Bool := ν.withDensity fun _ ↦ ENNReal.ofReal (1 / 2)
  have hunif_s : ∀ b : Bool, unif {b} = ENNReal.ofReal (1 / 2) := fun b ↦ by simp [unif, ν]
  have hunif_prob : IsProbabilityMeasure unif := ⟨by
    rw [show (Set.univ : Set Bool) = {false} ∪ {true} by ext b; cases b <;> simp,
      measure_union (Set.disjoint_singleton.mpr (by decide)) (MeasurableSet.singleton true),
      hunif_s false, hunif_s true, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hunif_real : ∀ b : Bool, unif.real {b} = 1 / 2 := fun b ↦ by
    rw [Measure.real, hunif_s b, ENNReal.toReal_ofReal (by norm_num)]
  let unifK : Kernel Bool Bool := Kernel.const Bool unif
  have hunifK_markov : IsMarkovKernel unifK := ⟨fun _ ↦ hunif_prob⟩
  refine ⟨unif, unif, fun _ ↦ unifK, fun _ ↦ unifK, unifK, fun _ ↦ unifK,
    fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ _ ↦ 1 / 2,
    fun _ _ _ ↦ 1 / 2, fun _ _ _ ↦ 1 / 2, ?_⟩
  dsimp only
  have hmarg1 : markovChainMarginal (fun _ : ℕ ↦ unifK) false 1 = unif := by
    rw [markovChainMarginal_succ, markovChainMarginal_zero, Measure.dirac_bind unifK.measurable];
      rfl
  have hL0 : (∫ x₁ : Bool, -Real.log (1 / 2 : ℝ) ∂(markovChainMarginal (fun _ : ℕ ↦ unifK) false
    1)) =
      Real.log 2 := by rw [hmarg1, integral_const, probReal_univ, one_smul, one_div, Real.log_inv,
        neg_neg]
  have hL0_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkl_dirac : (InformationTheory.klDiv (Measure.dirac false) unif).toReal = Real.log 2 := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun b ↦ by rw [hunif_s b]; norm_num),
      Fintype.sum_bool]
    have h1 : (Measure.dirac false).real {false} = 1 := by simp [Measure.real]
    have h2 : (Measure.dirac false).real {true} = 0 := by simp [Measure.real]
    simp only [h1, h2, hunif_real, zero_mul, Real.log_zero, mul_zero, one_mul, one_div,
      div_inv_eq_mul]
    rw [probReal_univ, probReal_univ, zero_add, add_sub_cancel_right, ENNReal.toReal_ofReal
      hL0_pos.le]
  have hLy : (InformationTheory.klDiv unif unif).toReal = 0 := by simp
  have hLm : (∫ _ : Bool, (InformationTheory.klDiv (markovChainMarginal (fun _ : ℕ ↦ unifK) false 1)
      unif).toReal ∂unif) = 0 := by rw [hmarg1, InformationTheory.klDiv_self, ENNReal.toReal_zero,
        integral_zero]
  have hdecomp := elbo_telescoping_decomposition (S := Bool) (ν := ν) false (m := 1) le_rfl
    unif (fun _ ↦ unifK) (fun _ ↦ unifK) unif unifK (fun _ ↦ unifK)
    (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2)
    (fun _ _ _ ↦ 1 / 2) (fun _ _ _ ↦ 1 / 2) (fun _ _ _ ↦ 1 / 2)
    measurable_const measurable_const (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) measurable_const (fun _ ↦ measurable_const) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
    rfl rfl (fun _ _ ↦ rfl) (fun {t} ht ↦ by
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      induction t' with
      | zero => exact hmarg1
      | succ t' ih =>
        rw [markovChainMarginal_succ, ih (Nat.succ_pos t')]; ext s hs
        rw [Measure.bind_apply hs unifK.aemeasurable]
        simp only [unifK, Kernel.const_apply, lintegral_const, measure_univ, mul_one]; rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun {_} _ _ _ ↦ rfl)
    Integrable.of_finite Integrable.of_finite Integrable.of_finite (fun _ _ ↦ Integrable.of_finite)
  have hIcc2 : (Finset.Icc 2 1 : Finset ℕ) = ∅ := rfl
  have hsum2 : (∑ t ∈ Finset.Icc 2 1, ∫ x_t : Bool,
      (InformationTheory.klDiv (posteriorAtStep (fun _ : ℕ ↦ unifK) false t x_t)
        (unifK x_t)).toReal ∂(markovChainMarginal (fun _ : ℕ ↦ unifK) false t)) = 0 := rfl
  have hsum1 : (∑ t ∈ Finset.Icc 1 1, ∫ x_t : Bool,
      (InformationTheory.klDiv (posteriorAtStep (fun _ : ℕ ↦ unifK) false t x_t)
        (unifK x_t)).toReal ∂(markovChainMarginal (fun _ : ℕ ↦ unifK) false t)) = Real.log 2 := by
    rw [show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl, Finset.sum_singleton]
    simp_rw [fun x₁ : Bool ↦ posteriorAtStep_apply_one (fun _ : ℕ ↦ unifK) false x₁]
    change (∫ _ : Bool, (InformationTheory.klDiv (Measure.dirac false) unif).toReal
      ∂(markovChainMarginal (fun _ : ℕ ↦ unifK) false 1)) = Real.log 2
    rw [hkl_dirac, hmarg1, integral_const, probReal_univ, one_smul]
  have hLm' : (∫ y_r : Bool, (InformationTheory.klDiv (markovChainMarginal (fun _ : ℕ ↦ unifK)
    false 1)
      (unifK y_r)).toReal ∂unif) = 0 := hLm
  refine ⟨hL0 ▸ hL0_pos, ?_, ?_, ?_, ?_⟩
  · rw [hdecomp, hIcc2, Finset.sum_empty, hLy, hL0, hLm']; ring
  · rw [hdecomp, hsum2, hIcc2, Finset.sum_empty]
  · rw [hLy, hL0, hLm', hsum1]; ring
  · rw [hdecomp, hIcc2, Finset.sum_empty, hLy, hL0, hLm', hsum1]; linarith

/-! ### Rao-Blackwellized posterior KL divergence and training loss -/

/-- Exact forward posterior conditional mean
`\tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0)`. -/
def posteriorMeanTarget {k : ℕ} (α : ℕ → ℝ) (t : ℕ) (x₀ x_t : EuclideanSpace ℝ (Fin (2 * k))) :
    EuclideanSpace ℝ (Fin (2 * k)) :=
  ((Real.sqrt (cumAlpha α (t - 1)) * (1 - α t)) / (1 - cumAlpha α t)) • x₀ +
    ((Real.sqrt (α t) * (1 - cumAlpha α (t - 1))) / (1 - cumAlpha α t)) • x_t

@[simp] theorem posteriorMeanTarget_def {k : ℕ} (α : ℕ → ℝ) (t : ℕ)
    (x₀ x_t : EuclideanSpace ℝ (Fin (2 * k))) : posteriorMeanTarget α t x₀ x_t =
      ((Real.sqrt (cumAlpha α (t - 1)) * (1 - α t)) / (1 - cumAlpha α t)) • x₀ +
        ((Real.sqrt (α t) * (1 - cumAlpha α (t - 1))) / (1 - cumAlpha α t)) • x_t := rfl

/-- Noise-parameterized reverse mean `\boldsymbol{\mu}_\theta(\mathbf{x}_t, t)` computed from
predicted noise `\hat{\boldsymbol{\epsilon}}`. -/
def predictedMean {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (t : ℕ)
    (x_t ε_hat : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  (1 / Real.sqrt (α t)) • (x_t - ((1 - α t) / Real.sqrt (1 - cumAlpha α t)) • W_n.toEuclideanLin
    ε_hat)

@[simp] theorem predictedMean_def {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (t : ℕ)
    (x_t ε_hat : EuclideanSpace ℝ (Fin (2 * k))) : predictedMean α W_n t x_t ε_hat =
      (1 / Real.sqrt (α t)) •
        (x_t - ((1 - α t) / Real.sqrt (1 - cumAlpha α t)) • W_n.toEuclideanLin ε_hat) := rfl

/-- Along `forwardReparam`, `posteriorMeanTarget` equals `predictedMean` at
`\boldsymbol{\epsilon}`. -/
theorem posteriorMean_reparameterized_eq {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ ε : EuclideanSpace ℝ (Fin (2 * k))) {t : ℕ} (ht : 1 ≤ t) :
    posteriorMeanTarget α t x₀ (forwardReparam α W_n x₀ t ε) =
      predictedMean α W_n t (forwardReparam α W_n x₀ t ε) ε := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have ha_pos := cumAlpha_pos α hpos t'; have hb_pos := hpos (t' + 1)
  have h1sub_pos := one_sub_cumAlpha_pos α hpos hlt (Nat.succ_pos t')
  ext j
  simp only [posteriorMeanTarget_def, predictedMean_def, forwardReparam_def,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change ((Real.sqrt (cumAlpha α t') * (1 - α (t' + 1))) / (1 - cumAlpha α (t' + 1))) * x₀.ofLp j +
      ((Real.sqrt (α (t' + 1)) * (1 - cumAlpha α t')) / (1 - cumAlpha α (t' + 1))) *
        (Real.sqrt (cumAlpha α (t' + 1)) * x₀.ofLp j +
          Real.sqrt (1 - cumAlpha α (t' + 1)) * (W_n.toEuclideanLin ε).ofLp j) =
    (1 / Real.sqrt (α (t' + 1))) * ((Real.sqrt (cumAlpha α (t' + 1)) * x₀.ofLp j +
          Real.sqrt (1 - cumAlpha α (t' + 1)) * (W_n.toEuclideanLin ε).ofLp j) -
        ((1 - α (t' + 1)) / Real.sqrt (1 - cumAlpha α (t' + 1))) * (W_n.toEuclideanLin ε).ofLp j)
  rw [cumAlpha_succ, Real.sqrt_mul ha_pos.le]
  set s₂ := Real.sqrt (α (t' + 1)); set s₃ := Real.sqrt (1 - cumAlpha α t' * α (t' + 1))
  have hs₂ : s₂ ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hs₃ : s₃ ≠ 0 := (Real.sqrt_pos.mpr (by rw [← cumAlpha_succ]; exact h1sub_pos)).ne'
  have h1sub_eq : 1 - cumAlpha α t' * α (t' + 1) = s₃ ^ 2 :=
    (Real.sq_sqrt (by rw [← cumAlpha_succ]; exact h1sub_pos.le)).symm
  have hb_eq : α (t' + 1) = s₂ ^ 2 := (Real.sq_sqrt hb_pos.le).symm
  have hs3_sq : s₃ ^ 2 = 1 - cumAlpha α t' * s₂ ^ 2 := by rw [← h1sub_eq, hb_eq]
  have hs3_cu : s₃ ^ 3 = s₃ * (1 - cumAlpha α t' * s₂ ^ 2) := by rw [pow_succ, hs3_sq]; ring
  rw [h1sub_eq, hb_eq]; field_simp [hs₂, hs₃]; ring_nf; rw [hs3_cu, hs3_sq]; ring

/-- Closed-form Kullback–Leibler divergence between isotropic Gaussians centered at
`posteriorMeanTarget` and `predictedMean` in terms of the weighted noise error. -/
theorem klDiv_posterior_eq_weightedNoiseLoss {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ ε : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    {t : ℕ} (ht : 1 ≤ t) {v : ℝ} (hv : 0 < v) :
    let x_t := forwardReparam α W_n x₀ t ε
    InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian (posteriorMeanTarget α t x₀ x_t)
          (v • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)))
        (ProbabilityTheory.multivariateGaussian (predictedMean α W_n t x_t (epsTheta x_t t))
          (v • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))) =
      ENNReal.ofReal (((1 - α t) ^ 2 / (2 * v * α t * (1 - cumAlpha α t))) *
        ‖W_n.toEuclideanLin ε - W_n.toEuclideanLin (epsTheta x_t t)‖ ^ 2) := by
  intro x_t
  rw [InformationTheory.klDiv_multivariateGaussian_same_cov _ _ (Matrix.PosDef.one.smul hv),
    posteriorMean_reparameterized_eq α hpos hlt W_n x₀ ε ht]
  have hinv : (v • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))⁻¹ =
      v⁻¹ • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) := by
    simpa using inv_smul_matrix hv.ne' (Matrix.PosDef.one (n := Fin (2 * k)))
  have hinv_lin : ((v • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ))⁻¹).toEuclideanLin =
      v⁻¹ • LinearMap.id := by rw [hinv, map_smul, Matrix.toLpLin_one]
  have hdiff : predictedMean α W_n t x_t (epsTheta x_t t) - predictedMean α W_n t x_t ε =
      ((1 - α t) / (Real.sqrt (α t) * Real.sqrt (1 - cumAlpha α t))) •
        (W_n.toEuclideanLin ε - W_n.toEuclideanLin (epsTheta x_t t)) := by
    ext j; simp only [predictedMean_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hinv_lin, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    mul_pow, Real.sq_sqrt (hpos t).le, Real.sq_sqrt (one_sub_cumAlpha_pos α hpos hlt ht).le]
  congr 1; field_simp [hv.ne', (hpos t).ne', (one_sub_cumAlpha_pos α hpos hlt ht).ne']
private lemma channelModulusVec_bounds {k : ℕ} (h_c : Fin k → ℂ) {h_min h_max : ℝ}
    (hh_lower : ∀ i, h_min ≤ ‖h_c i‖) (hh_upper : ∀ i, ‖h_c i‖ ≤ h_max) (j : Fin (2 * k)) :
    h_min ≤ channelModulusVec h_c j ∧ channelModulusVec h_c j ≤ h_max := by
  by_cases hj : j.val < k
  · rw [channelModulusVec_apply_lt h_c j hj]; exact ⟨hh_lower ⟨j.val, hj⟩, hh_upper ⟨j.val, hj⟩⟩
  · have hjge : k ≤ j.val := Nat.le_of_not_lt hj
    rw [channelModulusVec_apply_ge h_c j hjge]; exact ⟨hh_lower ⟨j.val - k, by omega⟩, hh_upper
      ⟨j.val - k, by omega⟩⟩
private lemma normSq_mmseNoiseMatrix_toEuclideanLin {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    (u : EuclideanSpace ℝ (Fin (2 * k))) : ‖(mmseNoiseMatrix h_c σ).toEuclideanLin u‖ ^ 2 =
      ∑ j : Fin (2 * k), (mmseNoiseMatrix h_c σ j j) ^ 2 * u j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖((mmseNoiseMatrix h_c σ).toEuclideanLin u).ofLp j‖ ^ 2 = _
  rw [mmseNoiseMatrix_def, toEuclideanLin_diagonal_apply]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Matrix.diagonal_apply_eq]

/-- Upper diagonal eigenvalue bound comparing
`\|\mathbf{W}_n (\boldsymbol{\epsilon} - \hat{\boldsymbol{\epsilon}})\|_2^2` against
`\|\boldsymbol{\epsilon} - \hat{\boldsymbol{\epsilon}}\|_2^2`. -/
theorem weightedNoiseLoss_le_mul_noiseLoss {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    {h_min h_max : ℝ} (hh_min_nonneg : 0 ≤ h_min) (hden_pos : 0 < h_min ^ 2 + 2 * σ ^ 2)
    (hh_lower : ∀ i, h_min ≤ ‖h_c i‖) (hh_upper : ∀ i, ‖h_c i‖ ≤ h_max)
    (ε ε_hat : EuclideanSpace ℝ (Fin (2 * k))) :
    ‖(mmseNoiseMatrix h_c σ).toEuclideanLin (ε - ε_hat)‖ ^ 2 ≤
      (h_max / (h_min ^ 2 + 2 * σ ^ 2)) ^ 2 * ‖ε - ε_hat‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp [EuclideanSpace.norm_sq_eq]
  have hh_max_nonneg : 0 ≤ h_max := le_trans hh_min_nonneg (le_trans (hh_lower ⟨0, hk⟩) (hh_upper
    ⟨0, hk⟩))
  rw [normSq_mmseNoiseMatrix_toEuclideanLin, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hd_low, hd_high⟩ := channelModulusVec_bounds h_c hh_lower hh_upper j
  have hw_le : mmseNoiseMatrix h_c σ j j ≤ h_max / (h_min ^ 2 + 2 * σ ^ 2) := by
    rw [mmseNoiseMatrix_def, Matrix.diagonal_apply_eq]; exact div_le_div₀ hh_max_nonneg hd_high
      hden_pos (by nlinarith)
  have hw_nonneg : 0 ≤ mmseNoiseMatrix h_c σ j j := by
    rw [mmseNoiseMatrix_def, Matrix.diagonal_apply_eq]
    have hd_nonneg : 0 ≤ channelModulusVec h_c j := le_trans hh_min_nonneg hd_low; positivity
  have hw_sq : (mmseNoiseMatrix h_c σ j j) ^ 2 ≤ (h_max / (h_min ^ 2 + 2 * σ ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith [div_nonneg hh_max_nonneg hden_pos.le]) hw_le
  simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)

/-- Lower diagonal eigenvalue bound comparing
`\|\boldsymbol{\epsilon} - \hat{\boldsymbol{\epsilon}}\|_2^2` against
`\|\mathbf{W}_n (\boldsymbol{\epsilon} - \hat{\boldsymbol{\epsilon}})\|_2^2`. -/
theorem mul_noiseLoss_le_weightedNoiseLoss {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ)
    {h_min h_max : ℝ} (hh_min_nonneg : 0 ≤ h_min) (hden_pos : 0 < h_min ^ 2 + 2 * σ ^ 2)
    (hh_lower : ∀ i, h_min ≤ ‖h_c i‖) (hh_upper : ∀ i, ‖h_c i‖ ≤ h_max)
    (ε ε_hat : EuclideanSpace ℝ (Fin (2 * k))) :
    (h_min / (h_max ^ 2 + 2 * σ ^ 2)) ^ 2 * ‖ε - ε_hat‖ ^ 2 ≤
      ‖(mmseNoiseMatrix h_c σ).toEuclideanLin (ε - ε_hat)‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp [EuclideanSpace.norm_sq_eq]
  have hh_max_nonneg : 0 ≤ h_max := le_trans hh_min_nonneg (le_trans (hh_lower ⟨0, hk⟩) (hh_upper
    ⟨0, hk⟩))
  have hden_max_pos : 0 < h_max ^ 2 + 2 * σ ^ 2 := by
    have hsq : h_min ^ 2 ≤ h_max ^ 2 := sq_le_sq' (by linarith) (le_trans (hh_lower ⟨0, hk⟩)
      (hh_upper ⟨0, hk⟩)); linarith
  rw [normSq_mmseNoiseMatrix_toEuclideanLin, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hd_low, hd_high⟩ := channelModulusVec_bounds h_c hh_lower hh_upper j
  have hd_nonneg : 0 ≤ channelModulusVec h_c j := le_trans hh_min_nonneg hd_low
  have hden_j_pos : 0 < channelModulusVec h_c j ^ 2 + 2 * σ ^ 2 := by
    have hsq : h_min ^ 2 ≤ channelModulusVec h_c j ^ 2 := sq_le_sq' (by linarith) hd_low; linarith
  have hw_ge : h_min / (h_max ^ 2 + 2 * σ ^ 2) ≤ mmseNoiseMatrix h_c σ j j := by
    rw [mmseNoiseMatrix_def, Matrix.diagonal_apply_eq]; exact div_le_div₀ hd_nonneg hd_low
      hden_j_pos (by nlinarith)
  have hlow_nonneg : 0 ≤ h_min / (h_max ^ 2 + 2 * σ ^ 2) := div_nonneg hh_min_nonneg hden_max_pos.le
  have hw_sq : (h_min / (h_max ^ 2 + 2 * σ ^ 2)) ^ 2 ≤ (mmseNoiseMatrix h_c σ j j) ^ 2 :=
    sq_le_sq' (by linarith) hw_ge
  simpa [Real.norm_eq_abs, sq_abs] using mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)

/-- Single-step CDDM noise-prediction MSE loss at diffusion step `t`. -/
def cddmStepLoss {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) : ℝ :=
  ∫ ε, ‖ε - epsTheta (forwardReparam α W_n x₀ t ε) t‖ ^ 2 ∂
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k))))

@[simp] theorem cddmStepLoss_def {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) :
    cddmStepLoss α W_n x₀ epsTheta t = ∫ ε, ‖ε - epsTheta (forwardReparam α W_n x₀ t ε) t‖ ^ 2 ∂
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) := rfl
theorem cddmStepLoss_nonneg {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) :
    0 ≤ cddmStepLoss α W_n x₀ epsTheta t := integral_nonneg fun _ ↦ sq_nonneg _

/-- Full CDDM training objective averaged uniformly over `t \in \{1, \dots, T\}` and `dataLaw`. -/
def cddmTrainingLoss {k : ℕ} (dataLaw : Measure (EuclideanSpace ℝ (Fin (2 * k))))
    (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
    ∫ x, cddmStepLoss α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) epsTheta t ∂dataLaw

@[simp] theorem cddmTrainingLoss_def {k : ℕ} (dataLaw : Measure (EuclideanSpace ℝ (Fin (2 * k))))
    (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) :
    cddmTrainingLoss dataLaw h_c σ α T epsTheta = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
      ∫ x, cddmStepLoss α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x) epsTheta t ∂dataLaw := rfl
theorem cddmTrainingLoss_nonneg {k : ℕ} (dataLaw : Measure (EuclideanSpace ℝ (Fin (2 * k))))
    (h_c : Fin k → ℂ) (σ : ℝ) (α : ℕ → ℝ) (T : ℕ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) :
    0 ≤ cddmTrainingLoss dataLaw h_c σ α T epsTheta := by
  rw [cddmTrainingLoss_def]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
    integral_nonneg fun x ↦ cddmStepLoss_nonneg α (mmseNoiseMatrix h_c σ) (initialSource h_c σ x)
      epsTheta t)

/-! ### Reverse sampling algorithm, exact recovery, DDIM marginal, and Bayes posterior -/

/-- One-step clean source prediction `\hat{\mathbf{x}}_0` from noisy state `\mathbf{x}_t`. -/
def predictX0 {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (x_t : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  (1 / Real.sqrt (cumAlpha α t)) • (x_t - Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin
    (epsTheta x_t t))

@[simp] theorem predictX0_def {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ)
    (x_t : EuclideanSpace ℝ (Fin (2 * k))) : predictX0 α W_n epsTheta t x_t =
      (1 / Real.sqrt (cumAlpha α t)) •
        (x_t - Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin (epsTheta x_t t)) := rfl

/-- Exact noise prediction at step `t` recovers `\mathbf{x}_0` via `predictX0`. -/
theorem predictX0_forwardReparam_eq {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ ε : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ)
    (heps : epsTheta (forwardReparam α W_n x₀ t ε) t = ε) :
    predictX0 α W_n epsTheta t (forwardReparam α W_n x₀ t ε) = x₀ := by
  have hsqrt : Real.sqrt (cumAlpha α t) ≠ 0 := (Real.sqrt_pos.mpr (cumAlpha_pos α hpos t)).ne'
  rw [predictX0_def, heps, forwardReparam_def, add_sub_cancel_right, smul_smul,
    one_div_mul_cancel hsqrt, one_smul]

/-- Deterministic CDDM reverse sampling step computing `\mathbf{x}_{t-1}` from `\mathbf{x}_t`. -/
def reverseSampleStep {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (x_t : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  Real.sqrt (cumAlpha α (t - 1)) • predictX0 α W_n epsTheta t x_t +
    Real.sqrt (1 - cumAlpha α (t - 1)) • W_n.toEuclideanLin (epsTheta x_t t)

@[simp] theorem reverseSampleStep_def {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ)
    (x_t : EuclideanSpace ℝ (Fin (2 * k))) : reverseSampleStep α W_n epsTheta t x_t =
      Real.sqrt (cumAlpha α (t - 1)) • predictX0 α W_n epsTheta t x_t +
        Real.sqrt (1 - cumAlpha α (t - 1)) • W_n.toEuclideanLin (epsTheta x_t t) := rfl
theorem reverseSampleStep_one_eq {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (x₁ :
      EuclideanSpace ℝ (Fin (2 * k))) :
    reverseSampleStep α W_n epsTheta 1 x₁ = predictX0 α W_n epsTheta 1 x₁ := by simp
theorem reverseSampleStep_forwardReparam_eq {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ ε : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ)
    (heps : epsTheta (forwardReparam α W_n x₀ t ε) t = ε) :
    reverseSampleStep α W_n epsTheta t (forwardReparam α W_n x₀ t ε) =
      forwardReparam α W_n x₀ (t - 1) ε := by
  rw [reverseSampleStep_def, predictX0_forwardReparam_eq α hpos W_n x₀ ε epsTheta t heps,
    heps, forwardReparam_def]

/-- Multi-step CDDM reverse sampling algorithm iterating `reverseSampleStep` from `m` to `1`. -/
def sampleCDDM {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k))) :
    ℕ → EuclideanSpace ℝ (Fin (2 * k)) → EuclideanSpace ℝ (Fin (2 * k))
  | 0, x => x
  | t + 1, x => sampleCDDM α W_n epsTheta t (reverseSampleStep α W_n epsTheta (t + 1) x)

@[simp] theorem sampleCDDM_zero {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (x : EuclideanSpace ℝ (Fin (2 * k))) : sampleCDDM α W_n epsTheta 0 x = x := rfl
@[simp] theorem sampleCDDM_succ {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (x : EuclideanSpace ℝ (Fin (2 * k))) : sampleCDDM α W_n epsTheta (t + 1) x =
      sampleCDDM α W_n epsTheta t (reverseSampleStep α W_n epsTheta (t + 1) x) := rfl
theorem sampleCDDM_one {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (x₁ : EuclideanSpace ℝ (Fin (2 * k))) :
    sampleCDDM α W_n epsTheta 1 x₁ = predictX0 α W_n epsTheta 1 x₁ := by
  rw [sampleCDDM_succ, sampleCDDM_zero, reverseSampleStep_one_eq]

/-- Exact multi-step recovery theorem for `sampleCDDM`: if `epsTheta` recovers
`\boldsymbol{\epsilon}` for all `t ∈ Finset.Icc 1 m`, then `sampleCDDM` recovers `\mathbf{x}_0`
from `forwardReparam α W_n x₀ m ε`. -/
theorem sampleCDDM_exact_recovery {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ ε : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (m : ℕ) (heps : ∀ t ∈ Finset.Icc 1 m, epsTheta (forwardReparam α W_n x₀ t ε) t = ε) :
    sampleCDDM α W_n epsTheta m (forwardReparam α W_n x₀ m ε) = x₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩
    rw [sampleCDDM_succ,
      reverseSampleStep_forwardReparam_eq α hpos W_n x₀ ε epsTheta (m + 1) (heps (m + 1) hm_mem),
      Nat.add_sub_cancel]
    exact ih fun t ht ↦ heps t (Finset.Icc_subset_Icc_right (Nat.le_succ m) ht)

/-- Deterministic DDIM reverse transition map conditioned on `\mathbf{x}_0`. -/
def ddimDeterministicMap {k : ℕ} (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (x_t : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  Real.sqrt (cumAlpha α (t - 1)) • x₀ + Real.sqrt (1 - cumAlpha α (t - 1)) •
    ((1 / Real.sqrt (1 - cumAlpha α t)) • (x_t - Real.sqrt (cumAlpha α t) • x₀))

@[simp] theorem ddimDeterministicMap_def {k : ℕ} (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (x_t : EuclideanSpace ℝ (Fin (2 * k))) : ddimDeterministicMap α x₀ t x_t =
      Real.sqrt (cumAlpha α (t - 1)) • x₀ + Real.sqrt (1 - cumAlpha α (t - 1)) •
        ((1 / Real.sqrt (1 - cumAlpha α t)) • (x_t - Real.sqrt (cumAlpha α t) • x₀)) := rfl

/-- Pointwise action of `ddimDeterministicMap` on `forwardReparam` for `1 ≤ t`. -/
theorem ddimDeterministicMap_forwardReparam_eq {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ ε : EuclideanSpace ℝ (Fin (2 * k))) {t : ℕ} (ht : 1 ≤ t) :
    ddimDeterministicMap α x₀ t (forwardReparam α W_n x₀ t ε) = forwardReparam α W_n x₀ (t - 1) ε
      := by
  have hsqrt : Real.sqrt (1 - cumAlpha α t) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_cumAlpha_pos α hpos hlt ht)).ne'
  rw [ddimDeterministicMap_def, forwardReparam_def, add_sub_cancel_left, smul_smul, smul_smul,
    mul_assoc, one_div_mul_cancel hsqrt, mul_one, forwardReparam_def]

/-- Pushing forward `forwardMarginal α W_n x₀ t` (`1 ≤ t`) under `ddimDeterministicMap` yields
`forwardMarginal α W_n x₀ (t - 1)`. -/
theorem ddimDeterministicMap_marginal_eq {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i)
    (hlt : ∀ i, α i < 1) {W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ} (hWn : W_n.PosSemidef)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) {t : ℕ} (ht : 1 ≤ t) :
    (forwardMarginal α W_n x₀ t).map (ddimDeterministicMap α x₀ t) =
      forwardMarginal α W_n x₀ (t - 1) := by
  have hmeas_ddim : Measurable (ddimDeterministicMap α x₀ t) := by
    change Measurable fun x_t ↦ Real.sqrt (cumAlpha α (t - 1)) • x₀ +
      Real.sqrt (1 - cumAlpha α (t - 1)) •
        ((1 / Real.sqrt (1 - cumAlpha α t)) • (x_t - Real.sqrt (cumAlpha α t) • x₀))
    fun_prop
  have hmeas_rep : Measurable (forwardReparam α W_n x₀ t) := by
    change Measurable fun ε ↦ Real.sqrt (cumAlpha α t) • x₀ +
      Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε
    fun_prop
  rw [← forwardMarginal_eq_map_forwardReparam α hpos hlt hWn x₀ t, Measure.map_map hmeas_ddim
    hmeas_rep]
  have hcomp : ddimDeterministicMap α x₀ t ∘ forwardReparam α W_n x₀ t =
      forwardReparam α W_n x₀ (t - 1) :=
    funext fun ε ↦ ddimDeterministicMap_forwardReparam_eq α hpos hlt W_n x₀ ε ht
  rw [hcomp, forwardMarginal_eq_map_forwardReparam α hpos hlt hWn x₀ (t - 1)]

/-- Scalar posterior variance coefficient
`\tilde{\beta}_t = \frac{(1 - \alpha_t)(1 - \bar{\alpha}_{t-1})}{1 - \bar{\alpha}_t}`. -/
def bayesPosteriorCovScalar (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - α t) * (1 - cumAlpha α (t - 1)) / (1 - cumAlpha α t)

@[simp] theorem bayesPosteriorCovScalar_def (α : ℕ → ℝ) (t : ℕ) :
    bayesPosteriorCovScalar α t = (1 - α t) * (1 - cumAlpha α (t - 1)) / (1 - cumAlpha α t) := rfl
theorem bayesPosteriorCovScalar_pos (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1)
    {t : ℕ} (ht : 2 ≤ t) : 0 < bayesPosteriorCovScalar α t := by
  have h1 : 0 < 1 - α t := sub_pos.mpr (hlt t); have h2 := one_sub_cumAlpha_pos α hpos hlt (by
    omega : 1 ≤ t - 1); have h3 := one_sub_cumAlpha_pos α hpos hlt (by omega : 1 ≤ t)
  rw [bayesPosteriorCovScalar_def]; positivity

/-- For `2 ≤ t`, `\alpha_i \in (0, 1)`, and nonzero channel gains, the true Markov Bayes posterior
covariance `\tilde{\beta}_t \mathbf{W}_n^2` is strictly positive definite. -/
theorem bayesPosteriorCov_posDef {k : ℕ} (h_c : Fin k → ℂ) (σ : ℝ) (hh : ∀ i, h_c i ≠ 0)
    (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1) {t : ℕ} (ht : 2 ≤ t) :
    (bayesPosteriorCovScalar α t • (mmseNoiseMatrix h_c σ) ^ 2).PosDef :=
  (posDef_sq_mmseNoiseMatrix h_c σ hh).smul (bayesPosteriorCovScalar_pos α hpos hlt ht)

/-- When `0 < k`, `2 ≤ t`, `\alpha_i \in (0, 1)`, and all channel gains are nonzero, the true
Markov Bayes posterior covariance `\tilde{\beta}_t \mathbf{W}_n^2` is strictly nonzero. -/
theorem bayesPosteriorCov_ne_zero {k : ℕ} (hk : 0 < k) (h_c : Fin k → ℂ) (σ : ℝ)
    (hh : ∀ i, h_c i ≠ 0) (α : ℕ → ℝ) (hpos : ∀ i, 0 < α i) (hlt : ∀ i, α i < 1)
    {t : ℕ} (ht : 2 ≤ t) : bayesPosteriorCovScalar α t • (mmseNoiseMatrix h_c σ) ^ 2 ≠ 0 := by
  intro hzero; have hdet := (bayesPosteriorCov_posDef h_c σ hh α hpos hlt ht).det_pos
  let hne : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  rw [hzero, Matrix.det_zero] at hdet; exact lt_irrefl 0 hdet

end Papers.arxiv_2309_08895
