module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Yang and Zhengtao Gui,
   "An introduction on the multivariate normal-ratio distribution", arXiv:2310.14306,
   https://arxiv.org/abs/2310.14306. Original paper copyright (c) 2023 Sheng Yang and
   Zhengtao Gui, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14306.OddAndEvenDensity
public import Papers.arxiv_2310_14306.PushforwardDensity
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Demand Elasticity Applications of the Multivariate Normal-Ratio Distribution (`arXiv:2310.14306`)

Formalization of Section 4 (*Applications*) of *An introduction on the multivariate normal-ratio
distribution* by Sheng Yang and Zhengtao Gui (`main.tex`,
`arXiv:2310.14306`), expressing commodity price and income elasticities in a linear demand
regression model as a three-dimensional (`p = 3`, odd) multivariate normal-ratio vector.

## Main declarations

- **Deterministic linear-regression elasticity calculus (Section 4)**:
  `hasDerivAt_demandLinearModel_price`, `hasDerivAt_demandLinearModel_income`,
  `priceElasticity_eq_deriv_ratio`, `incomeElasticity_eq_deriv_ratio`.
- **Affine Gaussian and normal-ratio laws (Section 4)**:
  `det_elasticityAffineMatrix`, `elasticityAffineMatrix_vecMul_injective`, `posDef_elasticityCov`,
  `hasLaw_demand_and_scaled_inputs`, `demandTripleMean`, `demandTripleCov`,
  `posSemidef_demandTripleCov`, `posDef_demandTripleCov`,
  `hasLaw_triple_of_indep_bivariate_gaussianReal`, `hasLaw_elasticityPair_normalRatioMeasure`,
  `hasPDF_elasticityPair`, `pdf_elasticityPair_ae_eq_odd`,
  `hasLaw_elasticityPair_of_indep_bivariate_gaussianReal`,
  `hasPDF_elasticityPair_of_indep_bivariate_gaussianReal`,
  `pdf_elasticityPair_of_indep_ae_eq_odd`.
- **Concrete non-degenerate economic witness**:
  `economicDemandMean3`, `economicDemandCov3`, `economicDemandCov3_posDef`,
  `economicElasticityMean3`, `economicElasticityCov3`, `economicElasticityMean_eq`,
  `economicElasticityCov_eq`, `economicElasticityCov3_posDef`,
  `economic_demand_cov_and_indep_witness`, `economic_elasticity_witness`.

## Source correspondence

- **Section 4 (lines 242–270)**:
  - `hasDerivAt_demandLinearModel_price`, `hasDerivAt_demandLinearModel_income`,
    `priceElasticity_eq_deriv_ratio`, and `incomeElasticity_eq_deriv_ratio` formalize the partial
    derivatives and elasticity formulas
    $\varepsilon_p = (\partial y / y) / (\partial p / p) = \beta_1 p / y$ and
    $\varepsilon_m = (\partial y / y) / (\partial m / m) = \beta_2 m / y$ for
    $y = \beta_0 + \beta_1 p + \beta_2 m + \varepsilon$.
  - `hasLaw_triple_of_indep_bivariate_gaussianReal` builds the joint trivariate Gaussian law of
    $(p, m, \varepsilon)$ from bivariate normal $(p, m)$ and independent
    $\varepsilon \sim \mathcal{N}(0, v_\varepsilon)$; `hasLaw_demand_and_scaled_inputs` pushes it
    forward to $(y, \beta_1 p, \beta_2 m)$.
  - `hasLaw_elasticityPair_normalRatioMeasure`, `hasPDF_elasticityPair`, and
    `pdf_elasticityPair_ae_eq_odd` (together with their `*_of_indep_*` specializations) prove that
    $(\varepsilon_p, \varepsilon_m)$ has law `normalRatioMeasure` with explicit odd-dimension
    (`p = 3`) density `normalRatioPDFOdd` when $\beta_1 \ne 0$, $\beta_2 \ne 0$, and the covariance
    is positive definite.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2310_14306

/-! ### 1. Deterministic Linear-Regression Elasticity Calculus (Section 4) -/

section ElasticityCalculus

/-- Price partial derivative of the linear demand model `demandLinearModel`:
`∂y / ∂p = β₁`. -/
theorem hasDerivAt_demandLinearModel_price (β₀ β₁ β₂ p m ε : ℝ) :
    HasDerivAt (fun p' ↦ demandLinearModel β₀ β₁ β₂ p' m ε) β₁ p := by
  have hfn : (fun p' ↦ demandLinearModel β₀ β₁ β₂ p' m ε) =
      fun p' ↦ β₀ + β₁ * p' + (β₂ * m + ε) := by
    ext p'; rw [demandLinearModel_def]; ring
  rw [hfn]
  have h1 : HasDerivAt (fun p' : ℝ ↦ β₀ + β₁ * p') (0 + β₁ * 1) p :=
    (hasDerivAt_const p β₀).add ((hasDerivAt_id p).const_mul β₁)
  simpa only [zero_add, mul_one] using h1.add_const (β₂ * m + ε)

/-- Income partial derivative of the linear demand model `demandLinearModel`:
`∂y / ∂m = β₂`. -/
theorem hasDerivAt_demandLinearModel_income (β₀ β₁ β₂ p m ε : ℝ) :
    HasDerivAt (fun m' ↦ demandLinearModel β₀ β₁ β₂ p m' ε) β₂ m := by
  have hfn : (fun m' ↦ demandLinearModel β₀ β₁ β₂ p m' ε) =
      fun m' ↦ (β₀ + β₁ * p + ε) + β₂ * m' := by
    ext m'; rw [demandLinearModel_def]; ring
  rw [hfn]
  have h1 : HasDerivAt (fun m' : ℝ ↦ (β₀ + β₁ * p + ε) + β₂ * m') (0 + β₂ * 1) m :=
    (hasDerivAt_const m (β₀ + β₁ * p + ε)).add ((hasDerivAt_id m).const_mul β₂)
  simpa only [zero_add, mul_one] using h1

/-- Price elasticity equals `(p / y) * (∂y / ∂p)` under `demandLinearModel`. -/
theorem priceElasticity_eq_deriv_ratio (β₀ β₁ β₂ p m ε : ℝ) :
    p / demandLinearModel β₀ β₁ β₂ p m ε *
        deriv (fun p' ↦ demandLinearModel β₀ β₁ β₂ p' m ε) p =
      priceElasticity β₁ p (demandLinearModel β₀ β₁ β₂ p m ε) := by
  rw [(hasDerivAt_demandLinearModel_price β₀ β₁ β₂ p m ε).deriv, priceElasticity_def]
  ring

/-- Income elasticity equals `(m / y) * (∂y / ∂m)` under `demandLinearModel`. -/
theorem incomeElasticity_eq_deriv_ratio (β₀ β₁ β₂ p m ε : ℝ) :
    m / demandLinearModel β₀ β₁ β₂ p m ε *
        deriv (fun m' ↦ demandLinearModel β₀ β₁ β₂ p m' ε) m =
      incomeElasticity β₂ m (demandLinearModel β₀ β₁ β₂ p m ε) := by
  rw [(hasDerivAt_demandLinearModel_income β₀ β₁ β₂ p m ε).deriv, incomeElasticity_def]
  ring

end ElasticityCalculus

/-! ### 2. Multivariate Gaussian Law and Normal-Ratio Density of Elasticities (Section 4) -/

section ElasticityDistribution

/-- Determinant of `elasticityAffineMatrix β₁ β₂` equals `β₁ * β₂`. -/
theorem det_elasticityAffineMatrix (β₁ β₂ : ℝ) :
    (elasticityAffineMatrix β₁ β₂).det = β₁ * β₂ := by
  rw [Matrix.det_fin_three]
  simp only [elasticityAffineMatrix_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- When `β₁ ≠ 0` and `β₂ ≠ 0`, `vecMul` by `elasticityAffineMatrix β₁ β₂` is injective. -/
theorem elasticityAffineMatrix_vecMul_injective {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    Function.Injective (elasticityAffineMatrix β₁ β₂).vecMul := by
  intro v₁ v₂ hv
  have h2 : v₁ 0 = v₂ 0 := by
    have hv2 := congrFun hv 2
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hv2
  have h0 : v₁ 1 = v₂ 1 := by
    have hv0 := congrFun hv 0
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, elasticityAffineMatrix_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero] at hv0
    rw [h2] at hv0
    exact mul_right_cancel₀ hβ₁ (add_left_cancel hv0)
  have h1 : v₁ 2 = v₂ 2 := by
    have hv1 := congrFun hv 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, elasticityAffineMatrix_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero] at hv1
    rw [h2] at hv1
    exact mul_right_cancel₀ hβ₂ (add_left_cancel hv1)
  ext i
  fin_cases i
  · exact h2
  · exact h0
  · exact h1

/-- When `S₃` is positive definite and `β₁ ≠ 0`, `β₂ ≠ 0`, the transformed covariance
`elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose` is positive
definite. -/
theorem posDef_elasticityCov {S₃ : Matrix (Fin 3) (Fin 3) ℝ} (hS₃ : S₃.PosDef)
    {β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS₃.mul_mul_conjTranspose_same (elasticityAffineMatrix_vecMul_injective hβ₁ hβ₂)

/-- Mean vector `(μ₂ 0, μ₂ 1, 0)'` lifting a bivariate price-income mean `μ₂` to `(p, m, ε)`. -/
def demandTripleMean (μ₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ₂ 0, μ₂ 1, 0]

theorem demandTripleMean_def (μ₂ : EuclideanSpace ℝ (Fin 2)) :
    demandTripleMean μ₂ = WithLp.toLp 2 ![μ₂ 0, μ₂ 1, 0] := by rfl

@[simp, grind =]
theorem demandTripleMean_apply (μ₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    demandTripleMean μ₂ i = ![μ₂ 0, μ₂ 1, 0] i := by rfl

@[fun_prop]
theorem continuous_demandTripleMean : Continuous demandTripleMean := by
  rw [funext demandTripleMean_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  · simpa using PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  · exact continuous_const

@[fun_prop]
theorem measurable_demandTripleMean : Measurable demandTripleMean :=
  continuous_demandTripleMean.measurable

/-- Block-diagonal covariance matrix lifting a bivariate covariance `S₂` of `(p, m)` and an
independent error variance `vε` of `ε` to `(p, m, ε)`. -/
def demandTripleCov (S₂ : Matrix (Fin 2) (Fin 2) ℝ) (vε : ℝ≥0) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![S₂ 0 0, S₂ 0 1, 0], ![S₂ 1 0, S₂ 1 1, 0], ![0, 0, (vε : ℝ)]]

theorem demandTripleCov_def (S₂ : Matrix (Fin 2) (Fin 2) ℝ) (vε : ℝ≥0) :
    demandTripleCov S₂ vε =
      Matrix.of ![![S₂ 0 0, S₂ 0 1, 0], ![S₂ 1 0, S₂ 1 1, 0], ![0, 0, (vε : ℝ)]] := by rfl

@[simp, grind =]
theorem demandTripleCov_apply (S₂ : Matrix (Fin 2) (Fin 2) ℝ) (vε : ℝ≥0) (i j : Fin 3) :
    demandTripleCov S₂ vε i j =
      ![![S₂ 0 0, S₂ 0 1, 0], ![S₂ 1 0, S₂ 1 1, 0], ![0, 0, (vε : ℝ)]] i j := by rfl

@[fun_prop]
theorem continuous_demandTripleCov :
    Continuous (fun q : Matrix (Fin 2) (Fin 2) ℝ × ℝ≥0 ↦ demandTripleCov q.1 q.2) := by
  simp_rw [demandTripleCov_def]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop

@[fun_prop]
theorem measurable_demandTripleCov :
    Measurable (fun q : Matrix (Fin 2) (Fin 2) ℝ × ℝ≥0 ↦ demandTripleCov q.1 q.2) :=
  continuous_demandTripleCov.measurable

private lemma demandTripleCov_isHermitian {S₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₂ : S₂.IsHermitian) (vε : ℝ≥0) : (demandTripleCov S₂ vε).IsHermitian := by
  have h10 : S₂ 1 0 = S₂ 0 1 := by simpa using hS₂.apply 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10]

private lemma demandTripleCov_quad_eq (S₂ : Matrix (Fin 2) (Fin 2) ℝ) (vε : ℝ≥0)
    (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (demandTripleCov S₂ vε *ᵥ x) =
      star ![x 0, x 1] ⬝ᵥ (S₂ *ᵥ ![x 0, x 1]) + (vε : ℝ) * x 2 ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
    demandTripleCov_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- When `S₂` is positive semidefinite, `demandTripleCov S₂ vε` is positive semidefinite for any
error variance `vε : ℝ≥0`. -/
theorem posSemidef_demandTripleCov {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosSemidef)
    (vε : ℝ≥0) : (demandTripleCov S₂ vε).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (demandTripleCov_isHermitian hS₂.isHermitian vε) fun x ↦ ?_
  rw [demandTripleCov_quad_eq]
  have h1 : 0 ≤ star ![x 0, x 1] ⬝ᵥ (S₂ *ᵥ ![x 0, x 1]) :=
    hS₂.dotProduct_mulVec_nonneg ![x 0, x 1]
  have h2 : 0 ≤ (vε : ℝ) * x 2 ^ 2 := by positivity
  linarith

/-- When `S₂` is positive definite and `0 < vε`, `demandTripleCov S₂ vε` is positive definite. -/
theorem posDef_demandTripleCov {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosDef)
    {vε : ℝ≥0} (hvε : 0 < vε) : (demandTripleCov S₂ vε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (demandTripleCov_isHermitian hS₂.isHermitian vε) fun x hx ↦ ?_
  rw [demandTripleCov_quad_eq]
  have hvε_pos : (0 : ℝ) < vε := NNReal.coe_pos.mpr hvε
  have hnonneg : 0 ≤ star ![x 0, x 1] ⬝ᵥ (S₂ *ᵥ ![x 0, x 1]) :=
    hS₂.posSemidef.dotProduct_mulVec_nonneg ![x 0, x 1]
  by_cases h2 : x 2 = 0
  · have hxy : ![x 0, x 1] ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact h2
    have h1 : 0 < star ![x 0, x 1] ⬝ᵥ (S₂ *ᵥ ![x 0, x 1]) :=
      hS₂.dotProduct_mulVec_pos hxy
    have hsq : 0 ≤ (vε : ℝ) * x 2 ^ 2 := by positivity
    linarith
  · have hsq : 0 < (vε : ℝ) * x 2 ^ 2 := mul_pos hvε_pos (sq_pos_of_ne_zero h2)
    linarith

/-- Pushing the product of a bivariate Gaussian `multivariateGaussian μ₂ S₂` and an independent
centered error `gaussianReal 0 vε` into `EuclideanSpace ℝ (Fin 3)` yields
`multivariateGaussian (demandTripleMean μ₂) (demandTripleCov S₂ vε)`. -/
private lemma map_prod_bivariate_gaussianReal_eq (μ₂ : EuclideanSpace ℝ (Fin 2))
    {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosSemidef) (vε : ℝ≥0) :
    ((multivariateGaussian μ₂ S₂).prod (gaussianReal 0 vε)).map
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ WithLp.toLp 2 ![q.1 0, q.1 1, q.2]) =
      multivariateGaussian (demandTripleMean μ₂) (demandTripleCov S₂ vε) := by
  let φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ WithLp.toLp 2 ![q.1 0, q.1 1, q.2]
  have hφ_cont : Continuous φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
    · exact continuous_snd
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin 3)) (funext fun t ↦ ?_)
  let t₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t 0, t 1]
  have hinner : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ,
      ⟪φ q, t⟫ = ⟪q.1, t₂⟫ + t 2 * q.2 := fun q ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fin.sum_univ_three, Fin.sum_univ_two, φ, t₂, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  have hlhs : charFun (((multivariateGaussian μ₂ S₂).prod (gaussianReal 0 vε)).map φ) t =
      charFun (multivariateGaussian μ₂ S₂) t₂ * charFun (gaussianReal 0 vε) (t 2) := by
    rw [charFun_apply, integral_map hφ_cont.measurable.aemeasurable (by fun_prop)]
    have hsplit : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          Complex.exp ((⟪φ q, t⟫ : ℂ) * Complex.I)) =
        fun q ↦ Complex.exp ((⟪q.1, t₂⟫ : ℂ) * Complex.I) *
          Complex.exp ((t 2 * q.2 : ℂ) * Complex.I) := by
      ext q
      rw [hinner q, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
    rw [hsplit, integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((⟪x, t₂⟫ : ℂ) * Complex.I))
      (g := fun e : ℝ ↦ Complex.exp ((t 2 * e : ℂ) * Complex.I))]
    rw [← charFun_apply, ← charFun_apply_real]
  have hmean : ⟪t, demandTripleMean μ₂⟫ = ⟪t₂, μ₂⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fin.sum_univ_three, Fin.sum_univ_two, demandTripleMean_apply, t₂, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcov : t.ofLp ⬝ᵥ (demandTripleCov S₂ vε).mulVec t.ofLp =
      t₂.ofLp ⬝ᵥ S₂.mulVec t₂.ofLp + (vε : ℝ) * (t 2) ^ 2 := by
    simpa only [star_trivial] using demandTripleCov_quad_eq S₂ vε t.ofLp
  rw [hlhs, charFun_multivariateGaussian hS₂ t₂, charFun_gaussianReal (t 2),
    charFun_multivariateGaussian (posSemidef_demandTripleCov hS₂ vε) t,
    ← Complex.exp_add, hmean, hcov]
  congr 1
  push_cast
  ring

/-- Joint trivariate Gaussian law of `(p, m, ε)` when `(p, m)` follows `multivariateGaussian μ₂ S₂`,
`ε` follows `gaussianReal 0 vε`, and `(p, m)` is independent of `ε`. -/
theorem hasLaw_triple_of_indep_bivariate_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p m ε : Ω → ℝ} {μ₂ : EuclideanSpace ℝ (Fin 2)}
    {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosSemidef) {vε : ℝ≥0}
    (hpm : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) (multivariateGaussian μ₂ S₂) P)
    (hε : HasLaw ε (gaussianReal 0 vε) P)
    (hind : IndepFun (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) ε P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω, ε ω])
      (multivariateGaussian (demandTripleMean μ₂) (demandTripleCov S₂ vε)) P := by
  have _ : IsProbabilityMeasure P := hpm.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (WithLp.toLp 2 ![p ω, m ω], ε ω))
      ((multivariateGaussian μ₂ S₂).prod (gaussianReal 0 vε)) P :=
    hind.hasLaw_prod hpm hε
  let φ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ WithLp.toLp 2 ![q.1 0, q.1 1, q.2]
  have hφ_meas : Measurable φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_fst
    · exact measurable_snd
  have hφ_law : HasLaw φ (multivariateGaussian (demandTripleMean μ₂) (demandTripleCov S₂ vε))
      ((multivariateGaussian μ₂ S₂).prod (gaussianReal 0 vε)) := by
    rw [← map_prod_bivariate_gaussianReal_eq μ₂ hS₂ vε]
    exact hasLaw_map hφ_meas.aemeasurable
  have hcomp_eq : (fun ω ↦ φ (WithLp.toLp 2 ![p ω, m ω], ε ω)) =
      fun ω ↦ WithLp.toLp 2 ![p ω, m ω, ε ω] := by
    ext ω i; fin_cases i <;> simp [φ]
  rw [← hcomp_eq]
  exact hφ_law.fun_comp hprod

/-- Multivariate Gaussian law of `(y, β₁ p, β₂ m)` under the Section 4 linear demand model when
`(p, m, ε)` has law `multivariateGaussian μ₃ S₃`. -/
theorem hasLaw_demand_and_scaled_inputs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β₀ β₁ β₂ : ℝ} {p m ε : Ω → ℝ} {μ₃ : EuclideanSpace ℝ (Fin 3)}
    {S₃ : Matrix (Fin 3) (Fin 3) ℝ} (hS₃ : S₃.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω, ε ω]) (multivariateGaussian μ₃ S₃) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        ![demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω), β₁ * p ω, β₂ * m ω])
      (multivariateGaussian
        ((elasticityAffineMatrix β₁ β₂).toEuclideanLin μ₃ + elasticityOffset β₀)
        (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose)) P := by
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ (elasticityAffineMatrix β₁ β₂).toEuclideanLin x + elasticityOffset β₀
  have hf_meas : Measurable f :=
    ((elasticityAffineMatrix β₁ β₂).toEuclideanLin.continuous_of_finiteDimensional.add
      continuous_const).measurable
  have hf_law : HasLaw f
      (multivariateGaussian
        ((elasticityAffineMatrix β₁ β₂).toEuclideanLin μ₃ + elasticityOffset β₀)
        (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose))
      (multivariateGaussian μ₃ S₃) := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian μ₃ hS₃
      (elasticityAffineMatrix β₁ β₂) (elasticityOffset β₀)
    rw [← hmap]
    exact hasLaw_map hf_meas.aemeasurable
  have hcomp_eq : (fun ω ↦ f (WithLp.toLp 2 ![p ω, m ω, ε ω])) =
      fun ω ↦ WithLp.toLp 2
        ![demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω), β₁ * p ω, β₂ * m ω] := by
    ext ω i
    simp [f, elasticityAffine_apply]
  rw [← hcomp_eq]
  exact hf_law.fun_comp hX

private lemma normalRatioMap_demand_eq_elasticityPair {Ω : Type*} (β₀ β₁ β₂ : ℝ)
    (p m ε : Ω → ℝ) (ω : Ω) :
    normalRatioMap
        (WithLp.toLp 2 ![demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω), β₁ * p ω, β₂ * m ω]) =
      elasticityPair β₀ β₁ β₂ p m ε ω := by
  ext i
  fin_cases i
  · simp [normalRatioMap_apply, priceElasticity_def]
  · simp [normalRatioMap_apply, incomeElasticity_def]

/-- Under a multivariate Gaussian law for `(p, m, ε)`, the elasticity pair `(ε_p, ε_m)` follows
the multivariate normal-ratio law `normalRatioMeasure` with the transformed mean and covariance. -/
theorem hasLaw_elasticityPair_normalRatioMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β₀ β₁ β₂ : ℝ} {p m ε : Ω → ℝ} {μ₃ : EuclideanSpace ℝ (Fin 3)}
    {S₃ : Matrix (Fin 3) (Fin 3) ℝ} (hS₃ : S₃.PosSemidef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω, ε ω]) (multivariateGaussian μ₃ S₃) P) :
    HasLaw (elasticityPair β₀ β₁ β₂ p m ε)
      (normalRatioMeasure
        ((elasticityAffineMatrix β₁ β₂).toEuclideanLin μ₃ + elasticityOffset β₀)
        (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose)) P := by
  have hY := hasLaw_demand_and_scaled_inputs (β₀ := β₀) (β₁ := β₁) (β₂ := β₂) hS₃ hX
  have hratio : HasLaw (normalRatioMap (d := 2))
      (normalRatioMeasure
        ((elasticityAffineMatrix β₁ β₂).toEuclideanLin μ₃ + elasticityOffset β₀)
        (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose))
      (multivariateGaussian
        ((elasticityAffineMatrix β₁ β₂).toEuclideanLin μ₃ + elasticityOffset β₀)
        (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose)) :=
    ⟨measurable_normalRatioMap.aemeasurable, (normalRatioMeasure_def _ _).symm⟩
  have heq : (fun ω ↦ normalRatioMap (WithLp.toLp 2
      ![demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω), β₁ * p ω, β₂ * m ω])) =
      elasticityPair β₀ β₁ β₂ p m ε :=
    funext (normalRatioMap_demand_eq_elasticityPair β₀ β₁ β₂ p m ε)
  rw [← heq]
  exact hratio.fun_comp hY

/-- When `S₃` is positive definite and `β₁ ≠ 0`, `β₂ ≠ 0`, the elasticity vector `(ε_p, ε_m)`
admits a probability density function with respect to Lebesgue measure. -/
theorem hasPDF_elasticityPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β₀ β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {p m ε : Ω → ℝ}
    {μ₃ : EuclideanSpace ℝ (Fin 3)} {S₃ : Matrix (Fin 3) (Fin 3) ℝ} (hS₃ : S₃.PosDef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω, ε ω]) (multivariateGaussian μ₃ S₃) P) :
    HasPDF (elasticityPair β₀ β₁ β₂ p m ε) P := by
  have hY := hasLaw_demand_and_scaled_inputs (β₀ := β₀) (β₁ := β₁) (β₂ := β₂) hS₃.posSemidef hX
  have hSel := posDef_elasticityCov hS₃ hβ₁ hβ₂
  have hpdf := hasPDF_normalRatioMap_of_hasLaw hSel hY
  have heq : (fun ω ↦ normalRatioMap (WithLp.toLp 2
      ![demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω), β₁ * p ω, β₂ * m ω])) =
      elasticityPair β₀ β₁ β₂ p m ε :=
    funext (normalRatioMap_demand_eq_elasticityPair β₀ β₁ β₂ p m ε)
  rwa [heq] at hpdf

/-- When `S₃` is positive definite and `β₁ ≠ 0`, `β₂ ≠ 0`, the Lebesgue density of `(ε_p, ε_m)`
agrees almost everywhere with `ENNReal.ofReal ∘ normalRatioPDFOdd`. -/
theorem pdf_elasticityPair_ae_eq_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β₀ β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {p m ε : Ω → ℝ}
    {μ₃ : EuclideanSpace ℝ (Fin 3)} {S₃ : Matrix (Fin 3) (Fin 3) ℝ} (hS₃ : S₃.PosDef)
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω, ε ω]) (multivariateGaussian μ₃ S₃) P) :
    pdf (elasticityPair β₀ β₁ β₂ p m ε) P =ᵐ[volume]
      fun u ↦ ENNReal.ofReal
        (normalRatioPDFOdd (m := 1)
          ((elasticityAffineMatrix β₁ β₂).toEuclideanLin μ₃ + elasticityOffset β₀)
          (elasticityAffineMatrix β₁ β₂ * S₃ * (elasticityAffineMatrix β₁ β₂).transpose) u) := by
  have hY := hasLaw_demand_and_scaled_inputs (β₀ := β₀) (β₁ := β₁) (β₂ := β₂) hS₃.posSemidef hX
  have hSel := posDef_elasticityCov hS₃ hβ₁ hβ₂
  have hpdf := pdf_normalRatioMap_ae_eq hSel hY
  have heq : (fun ω ↦ normalRatioMap (WithLp.toLp 2
      ![demandLinearModel β₀ β₁ β₂ (p ω) (m ω) (ε ω), β₁ * p ω, β₂ * m ω])) =
      elasticityPair β₀ β₁ β₂ p m ε :=
    funext (normalRatioMap_demand_eq_elasticityPair β₀ β₁ β₂ p m ε)
  rw [heq] at hpdf
  refine hpdf.trans (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [normalRatioPDF_def, normalRatioPDFReal_eq_odd (m := 1) _ hSel u]

/-- When `(p, m)` has law `multivariateGaussian μ₂ S₂` (`S₂.PosSemidef`) and is independent of
`ε ~ gaussianReal 0 vε`, the elasticity vector `(ε_p, ε_m)` follows `normalRatioMeasure` with the
lifted trivariate mean and block-diagonal covariance transformed by `elasticityAffineMatrix`. -/
theorem hasLaw_elasticityPair_of_indep_bivariate_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β₀ β₁ β₂ : ℝ} {p m ε : Ω → ℝ} {μ₂ : EuclideanSpace ℝ (Fin 2)}
    {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosSemidef) {vε : ℝ≥0}
    (hpm : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) (multivariateGaussian μ₂ S₂) P)
    (hε : HasLaw ε (gaussianReal 0 vε) P)
    (hind : IndepFun (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) ε P) :
    HasLaw (elasticityPair β₀ β₁ β₂ p m ε)
      (normalRatioMeasure
        ((elasticityAffineMatrix β₁ β₂).toEuclideanLin (demandTripleMean μ₂) +
          elasticityOffset β₀)
        (elasticityAffineMatrix β₁ β₂ * demandTripleCov S₂ vε *
          (elasticityAffineMatrix β₁ β₂).transpose)) P :=
  hasLaw_elasticityPair_normalRatioMeasure (posSemidef_demandTripleCov hS₂ vε)
    (hasLaw_triple_of_indep_bivariate_gaussianReal hS₂ hpm hε hind)

/-- When `(p, m)` follows a nondegenerate bivariate Gaussian `multivariateGaussian μ₂ S₂`
(`S₂.PosDef`), `ε ~ gaussianReal 0 vε` (`0 < vε`) is independent of `(p, m)`, and `β₁ ≠ 0`,
`β₂ ≠ 0`, the elasticity vector `(ε_p, ε_m)` admits a Lebesgue density (`HasPDF`). -/
theorem hasPDF_elasticityPair_of_indep_bivariate_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β₀ β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {p m ε : Ω → ℝ}
    {μ₂ : EuclideanSpace ℝ (Fin 2)} {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosDef)
    {vε : ℝ≥0} (hvε : 0 < vε)
    (hpm : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) (multivariateGaussian μ₂ S₂) P)
    (hε : HasLaw ε (gaussianReal 0 vε) P)
    (hind : IndepFun (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) ε P) :
    HasPDF (elasticityPair β₀ β₁ β₂ p m ε) P :=
  hasPDF_elasticityPair hβ₁ hβ₂ (posDef_demandTripleCov hS₂ hvε)
    (hasLaw_triple_of_indep_bivariate_gaussianReal hS₂.posSemidef hpm hε hind)

/-- When `(p, m)` follows a nondegenerate bivariate Gaussian `multivariateGaussian μ₂ S₂`
(`S₂.PosDef`), `ε ~ gaussianReal 0 vε` (`0 < vε`) is independent of `(p, m)`, and `β₁ ≠ 0`,
`β₂ ≠ 0`, the Lebesgue density of `(ε_p, ε_m)` agrees a.e. with
`ENNReal.ofReal ∘ normalRatioPDFOdd`. -/
theorem pdf_elasticityPair_of_indep_ae_eq_odd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β₀ β₁ β₂ : ℝ} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {p m ε : Ω → ℝ}
    {μ₂ : EuclideanSpace ℝ (Fin 2)} {S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₂ : S₂.PosDef)
    {vε : ℝ≥0} (hvε : 0 < vε)
    (hpm : HasLaw (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) (multivariateGaussian μ₂ S₂) P)
    (hε : HasLaw ε (gaussianReal 0 vε) P)
    (hind : IndepFun (fun ω ↦ WithLp.toLp 2 ![p ω, m ω]) ε P) :
    pdf (elasticityPair β₀ β₁ β₂ p m ε) P =ᵐ[volume]
      fun u ↦ ENNReal.ofReal
        (normalRatioPDFOdd (m := 1)
          ((elasticityAffineMatrix β₁ β₂).toEuclideanLin (demandTripleMean μ₂) +
            elasticityOffset β₀)
          (elasticityAffineMatrix β₁ β₂ * demandTripleCov S₂ vε *
            (elasticityAffineMatrix β₁ β₂).transpose) u) :=
  pdf_elasticityPair_ae_eq_odd hβ₁ hβ₂ (posDef_demandTripleCov hS₂ hvε)
    (hasLaw_triple_of_indep_bivariate_gaussianReal hS₂.posSemidef hpm hε hind)

end ElasticityDistribution

/-! ### 3. Concrete Non-Degenerate Economic Demand Witness -/

section ConcreteEconomicWitness

/-- Concrete mean vector `(5, 20, 0)'` for `(p, m, ε)` in the Section 4 economic witness. -/
def economicDemandMean3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![5, 20, 0]

theorem economicDemandMean3_def : economicDemandMean3 = WithLp.toLp 2 ![5, 20, 0] := by rfl

@[simp, grind =]
theorem economicDemandMean3_apply (i : Fin 3) :
    economicDemandMean3 i = ![5, 20, 0] i := by rfl

/-- Concrete covariance matrix for `(p, m, ε)` with `Var(p) = 1`, `Var(m) = 4`,
`Cov(p, m) = -1 / 2`, and independent `ε ~ N(0, 1)`. -/
def economicDemandCov3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -1 / 2, 0], ![-1 / 2, 4, 0], ![0, 0, 1]]

theorem economicDemandCov3_def :
    economicDemandCov3 = Matrix.of ![![1, -1 / 2, 0], ![-1 / 2, 4, 0], ![0, 0, 1]] := by rfl

@[simp, grind =]
theorem economicDemandCov3_apply (i j : Fin 3) :
    economicDemandCov3 i j = ![![1, -1 / 2, 0], ![-1 / 2, 4, 0], ![0, 0, 1]] i j := by rfl

/-- The concrete demand covariance matrix `economicDemandCov3` is positive definite. -/
theorem economicDemandCov3_posDef : economicDemandCov3.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ (economicDemandCov3 *ᵥ x) =
        (x 0 - 1 / 2 * x 1) ^ 2 + 15 / 4 * x 1 ^ 2 + x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
        economicDemandCov3_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [hquad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2
    · by_cases h1' : x 1 = 0
      · have hpos : 0 < (x 0 - 1 / 2 * x 1) ^ 2 := by
          rw [h1', mul_zero, sub_zero]; exact sq_pos_of_ne_zero h0
        positivity
      · positivity
    · positivity
    · positivity

/-- Concrete transformed mean vector `(45, -5, 40)'` of `(y, β₁ p, β₂ m)` for
`β₀ = 10, β₁ = -1, β₂ = 2`. -/
def economicElasticityMean3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![45, -5, 40]

theorem economicElasticityMean3_def :
    economicElasticityMean3 = WithLp.toLp 2 ![45, -5, 40] := by rfl

@[simp, grind =]
theorem economicElasticityMean3_apply (i : Fin 3) :
    economicElasticityMean3 i = ![45, -5, 40] i := by rfl

/-- Concrete transformed covariance matrix of `(y, β₁ p, β₂ m)` for
`β₀ = 10, β₁ = -1, β₂ = 2`. -/
def economicElasticityCov3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![20, 2, 17], ![2, 1, 1], ![17, 1, 16]]

theorem economicElasticityCov3_def :
    economicElasticityCov3 = Matrix.of ![![20, 2, 17], ![2, 1, 1], ![17, 1, 16]] := by rfl

@[simp, grind =]
theorem economicElasticityCov3_apply (i j : Fin 3) :
    economicElasticityCov3 i j = ![![20, 2, 17], ![2, 1, 1], ![17, 1, 16]] i j := by rfl

/-- Transformed mean verification for the concrete economic witness. -/
theorem economicElasticityMean_eq :
    (elasticityAffineMatrix (-1) 2).toEuclideanLin economicDemandMean3 + elasticityOffset 10 =
      economicElasticityMean3 := by
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    norm_num

/-- Transformed covariance verification for the concrete economic witness. -/
theorem economicElasticityCov_eq :
    elasticityAffineMatrix (-1) 2 * economicDemandCov3 *
        (elasticityAffineMatrix (-1) 2).transpose =
      economicElasticityCov3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
    norm_num

/-- The concrete transformed elasticity covariance matrix `economicElasticityCov3` is positive
definite. -/
theorem economicElasticityCov3_posDef : economicElasticityCov3.PosDef := by
  rw [← economicElasticityCov_eq]
  exact posDef_elasticityCov economicDemandCov3_posDef (by norm_num) (by norm_num)

/-- **Concrete non-degenerate intended-domain economic witness**:
on `(EuclideanSpace ℝ (Fin 3), multivariateGaussian economicDemandMean3 economicDemandCov3)` with
correlated price and income (`Cov(p, m) = -1 / 2`), independent error `ε ~ N(0, 1)`, and
regression coefficients `β₀ = 10, β₁ = -1, β₂ = 2`, the elasticity vector `(ε_p, ε_m)` follows
`normalRatioMeasure economicElasticityMean3 economicElasticityCov3`, admits a Lebesgue density
(`HasPDF`), and its density agrees a.e. with the strictly positive odd-dimension (`p = 3`) closed
form `normalRatioPDFOdd`. -/
theorem economic_elasticity_witness :
    HasLaw (elasticityPair 10 (-1) 2 (fun x ↦ x 0) (fun x ↦ x 1) (fun x ↦ x 2))
      (normalRatioMeasure economicElasticityMean3 economicElasticityCov3)
      (multivariateGaussian economicDemandMean3 economicDemandCov3) ∧
    HasPDF (elasticityPair 10 (-1) 2 (fun x ↦ x 0) (fun x ↦ x 1) (fun x ↦ x 2))
      (multivariateGaussian economicDemandMean3 economicDemandCov3) ∧
    pdf (elasticityPair 10 (-1) 2 (fun x ↦ x 0) (fun x ↦ x 1) (fun x ↦ x 2))
      (multivariateGaussian economicDemandMean3 economicDemandCov3) =ᵐ[volume]
      (fun u ↦ ENNReal.ofReal
        (normalRatioPDFOdd (m := 1) economicElasticityMean3 economicElasticityCov3 u)) ∧
    ∀ u : EuclideanSpace ℝ (Fin 2),
      0 < normalRatioPDFOdd (m := 1) economicElasticityMean3 economicElasticityCov3 u := by
  have hX : HasLaw (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![x 0, x 1, x 2])
      (multivariateGaussian economicDemandMean3 economicDemandCov3)
      (multivariateGaussian economicDemandMean3 economicDemandCov3) := by
    have hid : (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![x 0, x 1, x 2]) = id := by
      ext x i; fin_cases i <;> rfl
    rw [hid]
    exact HasLaw.id
  have hlaw := hasLaw_elasticityPair_normalRatioMeasure (β₀ := 10) (β₁ := -1) (β₂ := 2)
    economicDemandCov3_posDef.posSemidef hX
  rw [economicElasticityMean_eq, economicElasticityCov_eq] at hlaw
  have hpdf := hasPDF_elasticityPair (β₀ := 10) (by norm_num : (-1 : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 0) economicDemandCov3_posDef hX
  have hae := pdf_elasticityPair_ae_eq_odd (β₀ := 10) (by norm_num : (-1 : ℝ) ≠ 0)
    (by norm_num : (2 : ℝ) ≠ 0) economicDemandCov3_posDef hX
  rw [economicElasticityMean_eq, economicElasticityCov_eq] at hae
  refine ⟨hlaw, hpdf, hae, fun u ↦ ?_⟩
  rw [← normalRatioPDFReal_eq_odd (m := 1) economicElasticityMean3 economicElasticityCov3_posDef u]
  exact normalRatioPDFReal_pos economicElasticityMean3 economicElasticityCov3_posDef u

/-- On the concrete canonical space
`(EuclideanSpace ℝ (Fin 3), multivariateGaussian economicDemandMean3 economicDemandCov3)`, price and
income have nonzero covariance `-1 / 2`, `(p, m)` has bivariate Gaussian law, `ε ~ N(0, 1)`, and
`(p, m)` is independent of `ε`. -/
theorem economic_demand_cov_and_indep_witness :
    let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
      multivariateGaussian economicDemandMean3 economicDemandCov3
    let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 20]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1 / 2], ![-1 / 2, 4]]
    cov[fun x ↦ x 0, fun x ↦ x 1; P] = -1 / 2 ∧
      HasLaw (fun x ↦ WithLp.toLp 2 ![x 0, x 1]) (multivariateGaussian μ₂ S₂) P ∧
      HasLaw (fun x ↦ x 2) (gaussianReal 0 1) P ∧
      IndepFun (fun x ↦ WithLp.toLp 2 ![x 0, x 1]) (fun x ↦ x 2) P := by
  intro P μ₂ S₂
  have hcov : cov[fun x ↦ x 0, fun x ↦ x 1; P] = -1 / 2 := by
    rw [covariance_eval_multivariateGaussian economicDemandCov3_posDef.posSemidef 0 1]
    simp
  have hpm : HasLaw (fun x ↦ WithLp.toLp 2 ![x 0, x 1]) (multivariateGaussian μ₂ S₂) P := by
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian economicDemandMean3
      economicDemandCov3_posDef.posSemidef (Fin.castSucc : Fin 2 → Fin 3)
    have hfn : (fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 fun k : Fin 2 ↦ x k.castSucc) =
        fun x ↦ WithLp.toLp 2 ![x 0, x 1] := by
      ext x k; fin_cases k <;> rfl
    have hμ₂ : (WithLp.toLp 2 fun k : Fin 2 ↦ economicDemandMean3 k.castSucc) = μ₂ := by
      ext k; fin_cases k <;> simp [μ₂]
    have hS₂ : economicDemandCov3.submatrix Fin.castSucc Fin.castSucc = S₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
    rw [hfn, hμ₂, hS₂] at hmap
    exact ⟨by fun_prop, hmap⟩
  have hε : HasLaw (fun x ↦ x 2) (gaussianReal 0 1) P := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := economicDemandMean3)
      economicDemandCov3_posDef.posSemidef (i := 2)
    have hm2 : economicDemandMean3 2 = 0 := by simp
    have hv2 : (economicDemandCov3 2 2).toNNReal = 1 := by simp
    rw [hm2, hv2] at hmp
    exact hmp.hasLaw
  have hind : IndepFun (fun x ↦ WithLp.toLp 2 ![x 0, x 1]) (fun x ↦ x 2) P := by
    have hS₂_psd : S₂.PosSemidef := by
      have hsub : S₂ = economicDemandCov3.submatrix Fin.castSucc Fin.castSucc := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
      rw [hsub]
      exact economicDemandCov3_posDef.posSemidef.submatrix _
    have hμ_eq : demandTripleMean μ₂ = economicDemandMean3 := by
      ext i; fin_cases i <;> simp [μ₂]
    have hS_eq : demandTripleCov S₂ 1 = economicDemandCov3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S₂]
    have hprod_map := map_prod_bivariate_gaussianReal_eq μ₂ hS₂_psd 1
    rw [hμ_eq, hS_eq] at hprod_map
    have hpair_law : HasLaw (fun x : EuclideanSpace ℝ (Fin 3) ↦ (WithLp.toLp 2 ![x 0, x 1], x 2))
        ((multivariateGaussian μ₂ S₂).prod (gaussianReal 0 1)) P := by
      refine ⟨by fun_prop, ?_⟩
      dsimp only [P]
      rw [← hprod_map, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : EuclideanSpace ℝ (Fin 3) ↦ (WithLp.toLp 2 ![x 0, x 1], x 2)) ∘
          fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ WithLp.toLp 2 ![q.1 0, q.1 1, q.2]) = id := by
        funext q
        refine Prod.ext ?_ rfl
        ext i; fin_cases i <;> rfl
      rw [hcomp, Measure.map_id]
    exact (indepFun_iff_hasLaw_prodMk_prod hpm hε).mpr hpair_law
  exact ⟨hcov, hpm, hε, hind⟩

end ConcreteEconomicWitness

end Papers.arxiv_2310_14306

end
