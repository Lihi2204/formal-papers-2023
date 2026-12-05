module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Helin, N Hyvönen, J Maaninen, J-P Puska,
   "Bayesian design of measurements for magnetorelaxometry imaging *", arXiv:2305.19940,
   https://arxiv.org/abs/2305.19940, DOI: https://doi.org/10.1088/1361-6420/ad07fd. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19940.TotalVariationPrior

/-!
# Lagged Diffusivity Iteration, MM Descent, and Global Convergence for MRXI

Formalization under standard Lean axioms of the Bayesian lagged diffusivity iteration in Section 3.2
(`\label{eq:step2}`, lines 307–321) and the inner TV stopping
criterion of Algorithm 4 (`\label{alg:basic_optimization}`, lines 465–470) of
`mrxi_opt.tex` (Helin, Hyvönen, Maaninen, and Puska) for sequential
Bayesian magnetorelaxometry imaging (MRXI).

## Main declarations

* **Lagged diffusivity iteration & MAP objective (`\label{eq:step2}`,
  lines 307–321)**:
  `laggedDiffStep`,
  `laggedDiffApproxCov`,
  `laggedDiffIter`,
  `tvMapObjective`,
  `laggedDiffApproxCov_eq_bayesLinearPostCov`,
  `posDef_laggedDiffApproxCov`,
  `laggedDiffStep_eq_bayesLinearPostMean`,
  `laggedDiffStep_normal_eq`.
* **Convexity, global MAP uniqueness, MM descent & convergence (`\label{alg:basic_optimization}`,
  lines 465–470)**:
  `strictConvexOn_tvMapObjective`,
  `tendsto_tvMapObjective_cobounded_atTop`,
  `existsUnique_tvMapObjective_minimizer`,
  `laggedDiffStep_eq_self_iff_minimizer`,
  `tvMapObjective_laggedDiffStep_add_quad_le`,
  `tvMapObjective_laggedDiffStep_le`,
  `tvMapObjective_laggedDiffStep_lt_of_ne`,
  `tendsto_sub_laggedDiffIter_zero`,
  `tendsto_laggedDiffIter_of_minimizer`,
  `exists_stopping_step_smoothedTVPrior`.
* **Intended-domain `W1p0` FEM witness**:
  `exists_fin2_ball_w1p0_laggedDiff_witness`.

## Source correspondence

* `mrxi_opt.tex`:
  * `\label{eq:step2}` (line 311): `laggedDiffStep`, `laggedDiffStep_eq_bayesLinearPostMean`,
    `laggedDiffStep_normal_eq`.
  * `\label{eq:posterior_cov}` (line 316): `laggedDiffApproxCov`,
    `laggedDiffApproxCov_eq_bayesLinearPostCov`, `posDef_laggedDiffApproxCov`.
  * Half-quadratic MM descent & global convergence to the unique MAP minimizer:
    `strictConvexOn_tvMapObjective`, `tendsto_tvMapObjective_cobounded_atTop`,
    `existsUnique_tvMapObjective_minimizer`, `laggedDiffStep_eq_self_iff_minimizer`,
    `tvMapObjective_laggedDiffStep_add_quad_le`, `tvMapObjective_laggedDiffStep_le`,
    `tvMapObjective_laggedDiffStep_lt_of_ne`, `tendsto_sub_laggedDiffIter_zero`,
    `tendsto_laggedDiffIter_of_minimizer`.
  * `\label{alg:basic_optimization}` (lines 465–470): `exists_stopping_step_smoothedTVPrior`.
  * `\label{sec:numerics}` (lines 484–487): `exists_fin2_ball_w1p0_laggedDiff_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2305_19940

open Filter MeasureTheory Matrix ProbabilityTheory Real Set TopologicalSpace TauCeti
  TauCeti.Probability
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace MatrixOrder NNReal
  RealInnerProductSpace Topology

/-! ### 5. Lagged Diffusivity Iteration, MAP Optimality, MM Descent, and Convergence -/

section LaggedDiffusivityIteration

variable {d Nc : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))} {m : Type*}
  [Fintype m] [DecidableEq m]

/-- One step of the Bayesian lagged diffusivity iteration:
$\widehat{c}_{k}^{(j)} = \Gamma^{(j-1)} K^\top
(K \Gamma^{(j-1)} K^\top + \gamma \Gamma_{\mathrm{noise}})^{-1} y$,
where $\Gamma^{(j-1)} = \Theta(\widehat{c}_k^{(j-1)})^{-1}$. -/
noncomputable def laggedDiffStep (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_prev : Fin Nc → ℝ) : Fin Nc → ℝ :=
  let Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
  (Γ_prev * K_stackᵀ * (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹) *ᵥ y_stack

/-- Definitional unfolding of `laggedDiffStep`. -/
lemma laggedDiffStep_def (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c_prev : Fin Nc → ℝ) :
    laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c_prev =
      let Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
      (Γ_prev * K_stackᵀ * (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹) *ᵥ
        y_stack := rfl

/-- Approximate Gaussian posterior covariance matrix associated with one lagged diffusivity step:
$\Gamma^{(j)} = \gamma^{-1} (\Gamma^{(j-1)} - \Gamma^{(j-1)} K^\top
(K \Gamma^{(j-1)} K^\top + \gamma \Gamma_{\mathrm{noise}})^{-1} K \Gamma^{(j-1)})$. -/
noncomputable def laggedDiffApproxCov (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ)
    (c_prev : Fin Nc → ℝ) : Matrix (Fin Nc) (Fin Nc) ℝ :=
  let Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
  γ⁻¹ • (Γ_prev - Γ_prev * K_stackᵀ *
    (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹ * K_stack * Γ_prev)

/-- Definitional unfolding of `laggedDiffApproxCov`. -/
lemma laggedDiffApproxCov_def (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (c_prev : Fin Nc → ℝ) :
    laggedDiffApproxCov T γ φ K_stack Γ_noise_stack c_prev =
      let Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
      γ⁻¹ • (Γ_prev - Γ_prev * K_stackᵀ *
        (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹ * K_stack * Γ_prev) := rfl

/-- Sequence of iterates produced by the Bayesian lagged diffusivity recursion starting from `c₀`
(`0 ↦ c₀`, `j + 1 ↦ laggedDiffStep ... (laggedDiffIter ... j)`). -/
noncomputable def laggedDiffIter (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c₀ : Fin Nc → ℝ) : ℕ → Fin Nc → ℝ
  | 0 => c₀
  | j + 1 => laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack
      (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j)

@[simp, grind =]
lemma laggedDiffIter_zero (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c₀ : Fin Nc → ℝ) :
    laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ 0 = c₀ := rfl

@[simp, grind =]
lemma laggedDiffIter_succ (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c₀ : Fin Nc → ℝ) (j : ℕ) :
    laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (j + 1) =
      laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack
        (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j) := rfl

/-- Total-variation regularized Bayesian MAP objective
$J(c) = \frac{1}{2} (y - K c)^\top \Gamma_{\mathrm{noise}}^{-1} (y - K c) + \gamma \Phi_T(c)$. -/
noncomputable def tvMapObjective (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c : Fin Nc → ℝ) : ℝ :=
  negLogPosterior γ (smoothedTVPrior T φ) K_stack Γ_noise_stack y_stack c

/-- Definitional unfolding of `tvMapObjective`. -/
lemma tvMapObjective_def (T γ : ℝ) (φ : Fin Nc → TauCeti.W1p0 volume Omega 2)
    (K_stack : Matrix m (Fin Nc) ℝ) (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ)
    (c : Fin Nc → ℝ) :
    tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c =
      negLogPosterior γ (smoothedTVPrior T φ) K_stack Γ_noise_stack y_stack c := rfl

private lemma posDef_smul_of_posDef {n : Type*} [Finite n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {s : ℝ} (hs : 0 < s) : (s • A).PosDef := by
  let _ := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hA.isHermitian.isSymm.smul s)) fun v hv ↦ ?_
  rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hs (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv)

private lemma posDef_add_smul_laggedDiffMatrix {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (c : Fin Nc → ℝ) :
    (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c).PosDef := by
  have h1 : (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hΓ.inv.posSemidef.conjTranspose_mul_mul_same K_stack
  exact Matrix.PosDef.posSemidef_add h1
    (posDef_smul_of_posDef (posDef_laggedDiffMatrix hT hOmega hli c) hγ)

private lemma laggedDiff_innov_eq {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (c_prev : Fin Nc → ℝ) :
    let Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
    (K_stack * (γ⁻¹ • Γ_prev) * K_stackᵀ + Γ_noise_stack)⁻¹ =
      γ • (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹ := by
  intro Γ_prev
  have hΓ_prev : Γ_prev.PosDef := (posDef_laggedDiffMatrix hT hOmega hli c_prev).inv
  have hM : (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack).PosDef := by
    have h1 : (K_stack * Γ_prev * K_stackᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hΓ_prev.posSemidef.mul_mul_conjTranspose_same K_stack
    exact Matrix.PosDef.posSemidef_add h1 (posDef_smul_of_posDef hΓ hγ)
  have hS_eq : K_stack * (γ⁻¹ • Γ_prev) * K_stackᵀ + Γ_noise_stack =
      γ⁻¹ • (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    rw [inv_mul_cancel₀ hγ.ne', one_smul]
  let _ : Invertible γ⁻¹ := invertibleOfNonzero (inv_ne_zero hγ.ne')
  have h_inv_smul := Matrix.inv_smul (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack) γ⁻¹
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hM.isUnit)
  rw [hS_eq, h_inv_smul]
  simp only [invOf_eq_inv, inv_inv]

/-- **Gaussian posterior covariance equivalence**: `laggedDiffApproxCov` equals
`bayesLinearPostCov (γ⁻¹ • (laggedDiffMatrix T φ c_prev)⁻¹) K_stack Γ_noise_stack` whenever
`0 < T`, `0 < γ`, $\Omega$ is bounded, `LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`. -/
theorem laggedDiffApproxCov_eq_bayesLinearPostCov {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (c_prev : Fin Nc → ℝ) :
    laggedDiffApproxCov T γ φ K_stack Γ_noise_stack c_prev =
      bayesLinearPostCov (γ⁻¹ • (laggedDiffMatrix T φ c_prev)⁻¹) K_stack Γ_noise_stack := by
  set Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
  rw [laggedDiffApproxCov_def, bayesLinearPostCov_def]
  dsimp only
  rw [laggedDiff_innov_eq hT hγ hOmega hli K_stack hΓ c_prev]
  have hM : (γ⁻¹ • Γ_prev) * K_stackᵀ *
      (γ • (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹) * K_stack * (γ⁻¹ • Γ_prev) =
      γ⁻¹ • (Γ_prev * K_stackᵀ * (K_stack * Γ_prev * K_stackᵀ + γ • Γ_noise_stack)⁻¹ *
        K_stack * Γ_prev) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp [hγ.ne']
  rw [hM, ← smul_sub]

/-- Strict positive definiteness of `laggedDiffApproxCov` whenever `0 < T`, `0 < γ`, $\Omega$ is
bounded, `LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`. -/
theorem posDef_laggedDiffApproxCov {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (c_prev : Fin Nc → ℝ) :
    (laggedDiffApproxCov T γ φ K_stack Γ_noise_stack c_prev).PosDef := by
  rw [laggedDiffApproxCov_eq_bayesLinearPostCov hT hγ hOmega hli K_stack hΓ c_prev]
  exact posDef_bayesLinearPostCov K_stack
    (posDef_smul_of_posDef (posDef_laggedDiffMatrix hT hOmega hli c_prev).inv (inv_pos.mpr hγ)) hΓ

/-- **Gaussian posterior mean equivalence**: `laggedDiffStep` equals the
zero-prior-mean linear-Gaussian posterior mean
`bayesLinearPostMean 0 (γ⁻¹ • (laggedDiffMatrix T φ c_prev)⁻¹) K_stack Γ_noise_stack y_stack`. -/
theorem laggedDiffStep_eq_bayesLinearPostMean {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c_prev : Fin Nc → ℝ) :
    laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c_prev =
      bayesLinearPostMean 0 (γ⁻¹ • (laggedDiffMatrix T φ c_prev)⁻¹)
        K_stack Γ_noise_stack y_stack := by
  set Γ_prev := (laggedDiffMatrix T φ c_prev)⁻¹
  rw [laggedDiffStep_def, bayesLinearPostMean_def]
  dsimp only
  rw [zero_add, Matrix.mulVec_zero, sub_zero,
    laggedDiff_innov_eq hT hγ hOmega hli K_stack hΓ c_prev,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]

/-- **Normal-equation characterization of `laggedDiffStep`**:
`(Kᵀ Γ_noise⁻¹ K + γ Θ(c_prev)) *ᵥ c_next = Kᵀ *ᵥ (Γ_noise⁻¹ *ᵥ y)`. -/
theorem laggedDiffStep_normal_eq {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c_prev : Fin Nc → ℝ) :
    (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c_prev) *ᵥ
        laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c_prev =
      K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) := by
  set Γ_0 := γ⁻¹ • (laggedDiffMatrix T φ c_prev)⁻¹
  have hΓ_0 : Γ_0.PosDef :=
    posDef_smul_of_posDef (posDef_laggedDiffMatrix hT hOmega hli c_prev).inv (inv_pos.mpr hγ)
  have hθ : laggedDiffMatrix T φ c_prev = (laggedDiffMatrix T φ c_prev)⁻¹⁻¹ :=
    (Matrix.nonsing_inv_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (posDef_laggedDiffMatrix hT hOmega hli c_prev).isUnit)).symm
  have hΓ0_inv : Γ_0⁻¹ = γ • laggedDiffMatrix T φ c_prev := by
    let _ : Invertible γ⁻¹ := invertibleOfNonzero (inv_ne_zero hγ.ne')
    have h_inv_smul := Matrix.inv_smul (laggedDiffMatrix T φ c_prev)⁻¹ γ⁻¹
      (Matrix.isUnit_iff_isUnit_det _ |>.mp
        (posDef_laggedDiffMatrix hT hOmega hli c_prev).inv.isUnit)
    rw [show Γ_0 = γ⁻¹ • (laggedDiffMatrix T φ c_prev)⁻¹ from rfl, h_inv_smul]
    simp only [invOf_eq_inv, inv_inv, ← hθ]
  have hprec : (bayesLinearPostCov Γ_0 K_stack Γ_noise_stack)⁻¹ =
      K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c_prev := by
    rw [inv_bayesLinearPostCov_eq_precision K_stack hΓ_0 hΓ, hΓ0_inv, add_comm]
  have hmean := bayesLinearPostMean_eq_mulVec_precision 0 K_stack hΓ_0 hΓ y_stack
  rw [Matrix.mulVec_zero, zero_add] at hmean
  rw [laggedDiffStep_eq_bayesLinearPostMean hT hγ hOmega hli K_stack hΓ y_stack c_prev, hmean,
    Matrix.mulVec_mulVec, ← hprec]
  have hmul_inv := Matrix.nonsing_inv_mul (bayesLinearPostCov Γ_0 K_stack Γ_noise_stack)
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (posDef_bayesLinearPostCov K_stack hΓ_0 hΓ).isUnit)
  rw [hmul_inv, Matrix.one_mulVec]

private lemma data_misfit_convexOn (K_stack : Matrix m (Fin Nc) ℝ)
    {Γ_noise_stack : Matrix m m ℝ} (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) :
    ConvexOn ℝ Set.univ (fun c : Fin Nc → ℝ ↦
      2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c)))) := by
  refine ⟨convex_univ, fun c₁ _ c₂ _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  let r₁ := y_stack - K_stack *ᵥ c₁
  let r₂ := y_stack - K_stack *ᵥ c₂
  have hr_comb : y_stack - K_stack *ᵥ (t₁ • c₁ + t₂ • c₂) = t₁ • r₁ + t₂ • r₂ := by
    ext i
    simp only [r₁, r₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    have h1 : y_stack i = (t₁ + t₂) * y_stack i := by rw [ht, one_mul]
    linarith
  have hsym : Γ_noise_stack⁻¹ᵀ = Γ_noise_stack⁻¹ := hΓ.inv.isHermitian.isSymm.eq
  have hcross : r₂ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₁) = r₁ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₂) := by
    rw [← Matrix.dotProduct_transpose_mulVec Γ_noise_stack⁻¹ r₁ r₂, hsym]
  have hnonneg : 0 ≤ (r₁ - r₂) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (r₁ - r₂)) := by
    simpa only [star_trivial] using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg (r₁ - r₂)
  have hgap : t₁ * (2⁻¹ * (r₁ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₁))) +
      t₂ * (2⁻¹ * (r₂ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₂))) -
      2⁻¹ * ((t₁ • r₁ + t₂ • r₂) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (t₁ • r₁ + t₂ • r₂))) =
      2⁻¹ * (t₁ * t₂) * ((r₁ - r₂) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (r₁ - r₂))) := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hcross]
    have h12 : t₁ ^ 2 = t₁ - t₁ * t₂ := by nlinarith
    have h22 : t₂ ^ 2 = t₂ - t₁ * t₂ := by nlinarith
    set a := r₁ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₁)
    set b := r₁ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₂)
    set c := r₂ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₂)
    have h2' : (2⁻¹ : ℝ) * (t₁ * t₂) * (a - b - (b - c)) =
        t₁ * (2⁻¹ * a) + t₂ * (2⁻¹ * c) -
          2⁻¹ * (t₁ * (t₁ * a + t₂ * b) + t₂ * (t₁ * b + t₂ * c)) := by
      have hsq : t₁ * t₁ * a + t₂ * t₂ * c = (t₁ - t₁ * t₂) * a + (t₂ - t₁ * t₂) * c := by
        rw [← sq, ← sq, h12, h22]
      linarith
    linarith
  have hdiff_nonneg : 0 ≤ 2⁻¹ * (t₁ * t₂) * ((r₁ - r₂) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (r₁ - r₂))) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg ht₁ ht₂)) hnonneg
  change 2⁻¹ * ((y_stack - K_stack *ᵥ (t₁ • c₁ + t₂ • c₂)) ⬝ᵥ
      (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ (t₁ • c₁ + t₂ • c₂)))) ≤
    t₁ • (2⁻¹ * (r₁ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₁))) + t₂ • (2⁻¹ * (r₂ ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ r₂)))
  rw [hr_comb, smul_eq_mul, smul_eq_mul]
  linarith

/-- Strict convexity of `tvMapObjective T γ φ K_stack Γ_noise_stack y_stack` on `Set.univ` when
`0 < T`, `0 < γ`, $\Omega$ is bounded, `LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`. -/
theorem strictConvexOn_tvMapObjective {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) :
    StrictConvexOn ℝ Set.univ (tvMapObjective T γ φ K_stack Γ_noise_stack y_stack) := by
  have hprior : StrictConvexOn ℝ Set.univ (fun c : Fin Nc → ℝ ↦ γ * smoothedTVPrior T φ c) := by
    refine ⟨convex_univ, fun c₁ _ c₂ _ hc t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
    have hlt := (strictConvexOn_smoothedTVPrior hT hOmega hli).2 (Set.mem_univ c₁)
      (Set.mem_univ c₂) hc ht₁ ht₂ ht
    simp only [smul_eq_mul] at hlt ⊢
    nlinarith
  have hconv : ConvexOn ℝ Set.univ (fun c : Fin Nc → ℝ ↦
      2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c)))) :=
    data_misfit_convexOn K_stack hΓ y_stack
  have hsum := hconv.add_strictConvexOn hprior
  have hfun : (fun c : Fin Nc → ℝ ↦
      2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c))) +
      γ * smoothedTVPrior T φ c) =
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack := rfl
  exact hfun ▸ hsum

private lemma continuous_tvMapObjective {T γ : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (K_stack : Matrix m (Fin Nc) ℝ)
    (Γ_noise_stack : Matrix m m ℝ) (y_stack : m → ℝ) :
    Continuous (tvMapObjective T γ φ K_stack Γ_noise_stack y_stack) := by
  have h1 : Continuous (fun c : Fin Nc → ℝ ↦
      2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c)))) := by
    have hr : Continuous (fun c : Fin Nc → ℝ ↦ y_stack - K_stack *ᵥ c) :=
      continuous_const.sub (continuous_const.matrix_mulVec continuous_id)
    exact continuous_const.mul (hr.dotProduct (continuous_const.matrix_mulVec hr))
  have h2 : Continuous (fun c : Fin Nc → ℝ ↦ γ * smoothedTVPrior T φ c) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun c ↦
      (hasFDerivAt_smoothedTVPrior hT hOmega φ c).continuousAt)
  exact (h1.add h2 : Continuous (fun c ↦
    2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c))) +
    γ * smoothedTVPrior T φ c))

private lemma hasFDerivAt_tvMapObjective {T γ : ℝ} (hT : 0 < T)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (φ : Fin Nc → TauCeti.W1p0 volume Omega 2) (K_stack : Matrix m (Fin Nc) ℝ)
    {Γ_noise_stack : Matrix m m ℝ} (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ)
    (c : Fin Nc → ℝ) :
    HasFDerivAt (tvMapObjective T γ φ K_stack Γ_noise_stack y_stack)
      (∑ j : Fin Nc,
        (((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ c -
          K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) +
          γ • (laggedDiffMatrix T φ c *ᵥ c)) j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j) c := by
  let A : Matrix (Fin Nc) (Fin Nc) ℝ := K_stackᵀ * Γ_noise_stack⁻¹ * K_stack
  let b : Fin Nc → ℝ := K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)
  have hsym : Γ_noise_stack⁻¹ᵀ = Γ_noise_stack⁻¹ := hΓ.inv.isHermitian.isSymm.eq
  have hA_symm : A.IsSymm := by
    change (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack)ᵀ = K_stackᵀ * Γ_noise_stack⁻¹ * K_stack
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsym, Matrix.mul_assoc]
  have h1 : ∀ w, (K_stack *ᵥ w) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) = w ⬝ᵥ b := fun w ↦ by
    rw [dotProduct_comm]
    exact (Matrix.dotProduct_transpose_mulVec K_stack w (Γ_noise_stack⁻¹ *ᵥ y_stack)).symm
  have h2 : ∀ w, y_stack ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (K_stack *ᵥ w)) = w ⬝ᵥ b := fun w ↦ by
    have ht := Matrix.dotProduct_transpose_mulVec Γ_noise_stack⁻¹ y_stack (K_stack *ᵥ w)
    rw [hsym] at ht
    rw [ht, h1 w]
  have h_quad_cross : ∀ u v, (K_stack *ᵥ u) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (K_stack *ᵥ v)) =
      u ⬝ᵥ (A *ᵥ v) := fun u v ↦ by
    have ht := Matrix.dotProduct_transpose_mulVec K_stack u (Γ_noise_stack⁻¹ *ᵥ (K_stack *ᵥ v))
    rw [dotProduct_comm, ← ht]
    dsimp only [A]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  let L_quad : (Fin Nc → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin Nc, (A *ᵥ c - b) j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j
  have h_diff_quad : HasFDerivAt (fun w : Fin Nc → ℝ ↦
      2⁻¹ * ((y_stack - K_stack *ᵥ w) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ w))))
      L_quad c := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : ∀ h : Fin Nc → ℝ,
        (2⁻¹ * ((y_stack - K_stack *ᵥ (c + h)) ⬝ᵥ
          (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ (c + h)))) -
        2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ
          (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c)))) - L_quad h =
          2⁻¹ * (h ⬝ᵥ (A *ᵥ h)) := fun h ↦ by
      have hsym_hc : c ⬝ᵥ (A *ᵥ h) = h ⬝ᵥ (A *ᵥ c) := by
        have ht := Matrix.dotProduct_transpose_mulVec A h c
        rw [hA_symm.eq] at ht
        exact ht.symm
      have hL : L_quad h = (A *ᵥ c) ⬝ᵥ h - b ⬝ᵥ h := by
        simp only [L_quad, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
        dotProduct_sub, sub_dotProduct, h1, h2, h_quad_cross]
      rw [hL, hsym_hc, dotProduct_comm (A *ᵥ c) h]
      have hbc : b ⬝ᵥ c = c ⬝ᵥ b := dotProduct_comm b c
      have hbh : b ⬝ᵥ h = h ⬝ᵥ b := dotProduct_comm b h
      linarith
    simp_rw [hrem]
    let C : ℝ := 2⁻¹ * ∑ i : Fin Nc, ∑ j : Fin Nc, |A i j|
    have hC_bound : ∀ h : Fin Nc → ℝ, ‖2⁻¹ * (h ⬝ᵥ (A *ᵥ h))‖ ≤ C * ‖h‖ ^ 2 := fun h ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      have hdot : |h ⬝ᵥ (A *ᵥ h)| ≤ (∑ i : Fin Nc, ∑ j : Fin Nc, |A i j|) * ‖h‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec]
        calc |∑ i : Fin Nc, h i * ∑ j : Fin Nc, A i j * h j|
            ≤ ∑ i : Fin Nc, |h i * ∑ j : Fin Nc, A i j * h j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin Nc, ‖h‖ * ∑ j : Fin Nc, |A i j| * ‖h‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              refine mul_le_mul (norm_le_pi_norm h i) ?_ (abs_nonneg _) (norm_nonneg _)
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (abs_nonneg _))
          _ = (∑ i : Fin Nc, ∑ j : Fin Nc, |A i j|) * ‖h‖ ^ 2 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc 2⁻¹ * |h ⬝ᵥ (A *ᵥ h)| ≤ 2⁻¹ * ((∑ i : Fin Nc, ∑ j : Fin Nc, |A i j|) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdot (by positivity)
        _ = C * ‖h‖ ^ 2 := by ring
    have ho : (fun h : Fin Nc → ℝ ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h : Fin Nc → ℝ ↦ h) :=
      Asymptotics.isLittleO_norm_right.mp
        ((Asymptotics.isLittleO_pow_id one_lt_two (𝕜 := ℝ)).comp_tendsto tendsto_norm_zero)
    exact (Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun h ↦ by
      simpa only [Real.norm_of_nonneg (sq_nonneg ‖h‖)] using hC_bound h⟩).trans_isLittleO ho
  have hsum := h_diff_quad.add ((hasFDerivAt_smoothedTVPrior hT hOmega φ c).const_mul γ)
  have hL_eq : L_quad + γ • (∑ j : Fin Nc, (laggedDiffMatrix T φ c *ᵥ c) j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j) =
      ∑ j : Fin Nc, ((A *ᵥ c - b + γ • (laggedDiffMatrix T φ c *ᵥ c)) j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j := by
    ext v
    simp only [L_quad, add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change HasFDerivAt (fun w ↦
    2⁻¹ * ((y_stack - K_stack *ᵥ w) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ w))) +
    γ * smoothedTVPrior T φ w)
    (∑ j : Fin Nc, ((A *ᵥ c - b + γ • (laggedDiffMatrix T φ c *ᵥ c)) j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j) c
  rw [← hL_eq]
  exact hsum

/-- Coercivity of `tvMapObjective`: `tvMapObjective` tends to `+∞` along `Bornology.cobounded`
whenever `0 < γ`, $\Omega$ is bounded, `LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`
(valid for every regularization parameter `T : ℝ`). -/
theorem tendsto_tvMapObjective_cobounded_atTop (T : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) :
    Tendsto (tvMapObjective T γ φ K_stack Γ_noise_stack y_stack)
      (Bornology.cobounded (Fin Nc → ℝ)) Filter.atTop := by
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · have : BoundedSpace (Fin 0 → ℝ) := ⟨by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 0 → ℝ)]
      exact ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩⟩
    rw [Bornology.cobounded_eq_bot]
    exact tendsto_bot
  · let _ : Nonempty (Fin Nc) := ⟨⟨0, hNc⟩⟩
    obtain ⟨β, hβ_pos, hβ⟩ := exists_norm_mul_le_smoothedTVPrior (T := T) hOmega hli
    have h_quad_nonneg : ∀ c : Fin Nc → ℝ,
        0 ≤ 2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c))) :=
      fun c ↦ mul_nonneg (by positivity)
        (by simpa only [star_trivial] using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg _)
    have h_low : ∀ c : Fin Nc → ℝ,
        (γ * β) * ‖c‖ ≤ tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c := fun c ↦ by
      rw [tvMapObjective_def, negLogPosterior_def]
      have h1 := mul_le_mul_of_nonneg_left (hβ c) hγ.le
      linarith [h_quad_nonneg c]
    exact tendsto_atTop_mono h_low
      (tendsto_norm_cobounded_atTop.const_mul_atTop (mul_pos hγ hβ_pos))

private lemma isCompact_tvSublevel {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c₀ : Fin Nc → ℝ) :
    Bornology.IsBounded {c : Fin Nc → ℝ |
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c₀} ∧
    IsCompact {c : Fin Nc → ℝ |
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c₀} := by
  let J := tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
  have hcoer := tendsto_tvMapObjective_cobounded_atTop T hγ hOmega hli K_stack hΓ y_stack
  have hev : ∀ᶠ c in Bornology.cobounded (Fin Nc → ℝ), J c₀ < J c :=
    hcoer.eventually_gt_atTop (J c₀)
  obtain ⟨R, hR⟩ := (Metric.isCobounded_iff_closedBall_compl_subset (0 : Fin Nc → ℝ)).mp hev
  have hbdd : Bornology.IsBounded {c : Fin Nc → ℝ | J c ≤ J c₀} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R 0, fun c hc ↦ ?_⟩
    by_contra hnot
    rw [Metric.mem_closedBall, not_le] at hnot
    have hmem : c ∈ (Metric.closedBall (0 : Fin Nc → ℝ) R)ᶜ := by
      simpa only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] using
        (le_max_left R 0).trans_lt hnot
    have hlt : J c₀ < J c := hR hmem
    have hle : J c ≤ J c₀ := hc
    linarith
  exact ⟨hbdd, Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_tvMapObjective hT hOmega φ K_stack Γ_noise_stack y_stack)
      continuous_const) hbdd⟩

/-- **Existence and uniqueness of the global TV-MAP minimizer**: when `0 < T`, `0 < γ`, $\Omega$
is bounded, `LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`, there exists a unique global
minimizer `c_star : Fin Nc → ℝ` of `tvMapObjective T γ φ K_stack Γ_noise_stack y_stack`. -/
theorem existsUnique_tvMapObjective_minimizer {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) :
    ∃! c_star : Fin Nc → ℝ, ∀ c : Fin Nc → ℝ,
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_star ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c := by
  have hcont := continuous_tvMapObjective (T := T) (γ := γ) hT hOmega φ K_stack Γ_noise_stack
    y_stack
  have hbdd := (isCompact_tvSublevel hT hγ hOmega hli K_stack hΓ y_stack 0).1
  obtain ⟨c_star, hc_min⟩ := hcont.exists_forall_le_of_isBounded 0 hbdd
  exact ⟨c_star, hc_min, fun c' hc'_min ↦
    (strictConvexOn_tvMapObjective hT hγ hOmega hli K_stack hΓ y_stack).eq_of_isMinOn
      (fun y _ ↦ hc'_min y) (fun y _ ↦ hc_min y) (Set.mem_univ c') (Set.mem_univ c_star)⟩

/-- **Fixed-point characterization of the TV-MAP minimizer**: for `0 < T`, `0 < γ`, bounded
$\Omega$, `LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`, `c_star` is a fixed point of
`laggedDiffStep` if and only if `c_star` is the global minimizer of `tvMapObjective`. -/
theorem laggedDiffStep_eq_self_iff_minimizer {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c_star : Fin Nc → ℝ) :
    laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c_star = c_star ↔
      ∀ c : Fin Nc → ℝ,
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_star ≤
          tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c := by
  let J := tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
  have hsc := strictConvexOn_tvMapObjective hT hγ hOmega hli K_stack hΓ y_stack
  have hgrad_zero_iff :
      ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ c_star -
        K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) +
        γ • (laggedDiffMatrix T φ c_star *ᵥ c_star) = 0) ↔
      laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c_star = c_star := by
    have hnorm := laggedDiffStep_normal_eq hT hγ hOmega hli K_stack hΓ y_stack c_star
    have hpd := posDef_add_smul_laggedDiffMatrix hT hγ hOmega hli K_stack hΓ c_star
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hpd.isUnit
    constructor
    · intro h0
      refine hinj (hnorm.trans ?_)
      rw [Matrix.add_mulVec, Matrix.smul_mulVec]
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    · intro hfix
      rw [hfix, Matrix.add_mulVec, Matrix.smul_mulVec] at hnorm
      ext i
      have hi := congr_fun hnorm i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
  constructor
  · intro hfix c
    by_cases hc : c = c_star
    · subst hc; rfl
    · let g : ℝ → ℝ := fun t ↦ J (c_star + t • (c - c_star))
      have hg_conv : ConvexOn ℝ Set.univ g := by
        refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
        have hcomb : c_star + (a • t₁ + b • t₂) • (c - c_star) =
            a • (c_star + t₁ • (c - c_star)) + b • (c_star + t₂ • (c - c_star)) := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have h1 : c_star i = (a + b) * c_star i := by rw [hab, one_mul]
          linarith
        dsimp only [g]
        rw [hcomb]
        exact hsc.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
      have hline : HasDerivAt (fun s : ℝ ↦ c_star + s • (c - c_star)) (c - c_star) 0 := by
        have hid : HasDerivAt (fun s : ℝ ↦ s) (1 : ℝ) 0 := hasDerivAt_id 0
        have hsm := hid.smul_const (c - c_star)
        have hconst := hsm.const_add c_star
        simpa only [one_smul] using hconst
      have hg_deriv0 : HasDerivAt g 0 0 := by
        have hL0 : (∑ j : Fin Nc, (((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ c_star -
            K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) +
            γ • (laggedDiffMatrix T φ c_star *ᵥ c_star)) j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Nc ↦ ℝ) j) = 0 := by
          have hz := hgrad_zero_iff.mpr hfix
          ext v
          simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
            zero_apply]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hj := congr_fun hz j
            rw [hj, Pi.zero_apply, zero_mul]
        have hfd : HasFDerivAt J (0 : (Fin Nc → ℝ) →L[ℝ] ℝ)
            (c_star + (0 : ℝ) • (c - c_star)) := by
          rw [zero_smul, add_zero]
          exact hL0 ▸ hasFDerivAt_tvMapObjective hT hOmega φ K_stack hΓ y_stack c_star
        have hcomp := hfd.comp_hasDerivAt 0 hline
        simpa only [g, Function.comp_def, zero_apply] using hcomp
      have hdiff0 : DifferentiableAt ℝ g 0 := hg_deriv0.differentiableAt
      have h0le := hg_conv.deriv_le_slope (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hdiff0
      rw [hg_deriv0.deriv, slope_def_field] at h0le
      have hval1 : g 1 = J c := by simp [g]
      have hval0 : g 0 = J c_star := by simp [g]
      rw [hval1, hval0, sub_zero, div_one] at h0le
      linarith
  · intro hmin
    have hloc : IsLocalMin J c_star := Filter.Eventually.of_forall hmin
    have hfd0 : fderiv ℝ J c_star = 0 := hloc.fderiv_eq_zero
    rw [(hasFDerivAt_tvMapObjective hT hOmega φ K_stack hΓ y_stack c_star).fderiv] at hfd0
    have hgrad0 : (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ c_star -
        K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) + γ • (laggedDiffMatrix T φ c_star *ᵥ c_star) =
        0 := by
      ext j
      have hcongr := DFunLike.congr_fun hfd0 (Pi.single j (1 : ℝ))
      simpa only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        zero_apply, Pi.zero_apply] using hcongr
    exact hgrad_zero_iff.mp hgrad0

private lemma quad_mm_algebra_identity {Nc : ℕ} {A Θ H : Matrix (Fin Nc) (Fin Nc) ℝ}
    {b c c' : Fin Nc → ℝ} {γ : ℝ} (hH : H = A + γ • Θ) (hnorm : H *ᵥ c' = b)
    (hcross : c ⬝ᵥ (H *ᵥ c') = c' ⬝ᵥ (H *ᵥ c)) :
    2⁻¹ * (c' ⬝ᵥ (A *ᵥ c') - c ⬝ᵥ (A *ᵥ c)) - (c' - c) ⬝ᵥ b +
      γ * (2⁻¹ * (c' ⬝ᵥ (Θ *ᵥ c') - c ⬝ᵥ (Θ *ᵥ c))) +
      2⁻¹ * ((c' - c) ⬝ᵥ (H *ᵥ (c' - c))) = 0 := by
  have h1 : c' ⬝ᵥ (H *ᵥ c') - c ⬝ᵥ (H *ᵥ c) + (c' - c) ⬝ᵥ (H *ᵥ (c' - c)) =
      2 * ((c' - c) ⬝ᵥ b) := by
    rw [← hnorm]
    simp only [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, hcross]
    ring
  have h2 : c' ⬝ᵥ (H *ᵥ c') - c ⬝ᵥ (H *ᵥ c) =
      (c' ⬝ᵥ (A *ᵥ c') - c ⬝ᵥ (A *ᵥ c)) + γ * (c' ⬝ᵥ (Θ *ᵥ c') - c ⬝ᵥ (Θ *ᵥ c)) := by
    simp only [hH, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    ring
  linarith

private lemma quad_misfit_diff {m' : Type*} [Fintype m'] [DecidableEq m'] {Nc : ℕ}
    (K_stack : Matrix m' (Fin Nc) ℝ) {Γ_noise_stack : Matrix m' m' ℝ} (hΓ : Γ_noise_stack.PosDef)
    (y_stack : m' → ℝ) (c c' : Fin Nc → ℝ) :
    2⁻¹ * ((y_stack - K_stack *ᵥ c') ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c'))) -
      2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c))) =
      2⁻¹ * (c' ⬝ᵥ ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ c') -
        c ⬝ᵥ ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ c)) -
        ((c' - c) ⬝ᵥ (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack))) := by
  have hsym : Γ_noise_stack⁻¹ᵀ = Γ_noise_stack⁻¹ := hΓ.inv.isHermitian.isSymm.eq
  have hb1 : ∀ w, (K_stack *ᵥ w) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) =
      w ⬝ᵥ (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)) := fun w ↦ by
    rw [dotProduct_comm]
    exact (Matrix.dotProduct_transpose_mulVec K_stack w (Γ_noise_stack⁻¹ *ᵥ y_stack)).symm
  have hb2 : ∀ w, y_stack ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (K_stack *ᵥ w)) =
      w ⬝ᵥ (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)) := fun w ↦ by
    have ht := Matrix.dotProduct_transpose_mulVec Γ_noise_stack⁻¹ y_stack (K_stack *ᵥ w)
    rw [hsym] at ht
    rw [ht, hb1 w]
  have hA : ∀ u v, (K_stack *ᵥ u) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (K_stack *ᵥ v)) =
      u ⬝ᵥ ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ v) := fun u v ↦ by
    have ht := Matrix.dotProduct_transpose_mulVec K_stack u (Γ_noise_stack⁻¹ *ᵥ (K_stack *ᵥ v))
    rw [dotProduct_comm, ← ht, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [dotProduct_sub, sub_dotProduct, Matrix.mulVec_sub, hb1, hb2, hA]
  have h1 : (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)) ⬝ᵥ c' =
      c' ⬝ᵥ (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)) := dotProduct_comm _ _
  have h2 : (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)) ⬝ᵥ c =
      c ⬝ᵥ (K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack)) := dotProduct_comm _ _
  linarith

/-- **Half-quadratic majorization-minimization (MM) quadratic descent inequality**: for every
`c : Fin Nc → ℝ`, setting `c' := laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c`,
$J(c') + \frac{1}{2}(c' - c)^\top (K^\top \Gamma_{\mathrm{noise}}^{-1} K + \gamma \Theta(c))
(c' - c) \le J(c)$. -/
theorem tvMapObjective_laggedDiffStep_add_quad_le {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c : Fin Nc → ℝ) :
    let c' := laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c
    tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c' +
        2⁻¹ * ((c' - c) ⬝ᵥ
          ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c) *ᵥ (c' - c))) ≤
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c := by
  intro c'
  let A := K_stackᵀ * Γ_noise_stack⁻¹ * K_stack
  let Θ := laggedDiffMatrix T φ c
  let H := A + γ • Θ
  have hH_symm : H.IsSymm := by
    change (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c)ᵀ =
      K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hΓ.inv.isHermitian.isSymm.eq, Matrix.transpose_smul,
      (isSymm_laggedDiffMatrix T φ c).eq, Matrix.mul_assoc]
  have hnorm : H *ᵥ c' = K_stackᵀ *ᵥ (Γ_noise_stack⁻¹ *ᵥ y_stack) :=
    laggedDiffStep_normal_eq hT hγ hOmega hli K_stack hΓ y_stack c
  have hcross_c' : c ⬝ᵥ (H *ᵥ c') = c' ⬝ᵥ (H *ᵥ c) := by
    have ht := Matrix.dotProduct_transpose_mulVec H c' c
    rw [hH_symm.eq] at ht
    exact ht.symm
  have h_prior : γ * smoothedTVPrior T φ c' ≤ γ * smoothedTVPrior T φ c +
      γ * (2⁻¹ * (c' ⬝ᵥ (Θ *ᵥ c') - c ⬝ᵥ (Θ *ᵥ c))) := by
    simpa only [mul_add] using
      mul_le_mul_of_nonneg_left (smoothedTVPrior_le_quad_majorant hT hOmega φ c c') hγ.le
  have hq_diff := quad_misfit_diff K_stack hΓ y_stack c c'
  have h_alg := quad_mm_algebra_identity (A := A) (Θ := Θ) (H := H) rfl hnorm hcross_c'
  have h_obj :
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c' -
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c =
      (2⁻¹ * ((y_stack - K_stack *ᵥ c') ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c'))) -
        2⁻¹ * ((y_stack - K_stack *ᵥ c) ⬝ᵥ (Γ_noise_stack⁻¹ *ᵥ (y_stack - K_stack *ᵥ c)))) +
        (γ * smoothedTVPrior T φ c' - γ * smoothedTVPrior T φ c) := by
    rw [tvMapObjective_def, negLogPosterior_def, tvMapObjective_def, negLogPosterior_def]
    ring
  linarith

/-- Monotone descent `tvMapObjective ... (laggedDiffStep ... c) ≤ tvMapObjective ... c`. -/
theorem tvMapObjective_laggedDiffStep_le {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c : Fin Nc → ℝ) :
    tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
        (laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c) ≤
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c := by
  have hdec := tvMapObjective_laggedDiffStep_add_quad_le hT hγ hOmega hli K_stack hΓ y_stack c
  have hpd := posDef_add_smul_laggedDiffMatrix hT hγ hOmega hli K_stack hΓ c
  have hnonneg : 0 ≤ 2⁻¹ * ((laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c - c) ⬝ᵥ
      ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c) *ᵥ
        (laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c - c))) :=
    mul_nonneg (by positivity)
      (by simpa only [star_trivial] using hpd.posSemidef.dotProduct_mulVec_nonneg _)
  linarith

/-- Strict descent `tvMapObjective ... (laggedDiffStep ... c) < tvMapObjective ... c` whenever
`laggedDiffStep ... c ≠ c`. -/
theorem tvMapObjective_laggedDiffStep_lt_of_ne {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) {c : Fin Nc → ℝ}
    (hne : laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c ≠ c) :
    tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
        (laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c) <
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c := by
  have hdec := tvMapObjective_laggedDiffStep_add_quad_le hT hγ hOmega hli K_stack hΓ y_stack c
  have hpd := posDef_add_smul_laggedDiffMatrix hT hγ hOmega hli K_stack hΓ c
  have hpos : 0 < 2⁻¹ * ((laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c - c) ⬝ᵥ
      ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ c) *ᵥ
        (laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack c - c))) :=
    mul_pos (by positivity)
      (by simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne))
  linarith

private lemma laggedDiffIter_mem_sublevel {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c₀ : Fin Nc → ℝ) (j : ℕ) :
    tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
        (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j) ≤
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c₀ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [laggedDiffIter_succ]
    exact (tvMapObjective_laggedDiffStep_le hT hγ hOmega hli K_stack hΓ y_stack _).trans ih

/-- **Asymptotic regularity**: `laggedDiffIter ... (j + 1) - laggedDiffIter ... j → 0` as
`j → ∞`. -/
theorem tendsto_sub_laggedDiffIter_zero {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c₀ : Fin Nc → ℝ) :
    Tendsto (fun j : ℕ ↦
      laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (j + 1) -
        laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j) atTop (𝓝 0) := by
  let J := tvMapObjective T γ φ K_stack Γ_noise_stack y_stack
  let c := laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀
  have hK_comp := (isCompact_tvSublevel hT hγ hOmega hli K_stack hΓ y_stack c₀).2
  have hc₀_mem : c₀ ∈ {w : Fin Nc → ℝ | J w ≤ J c₀} := Set.mem_ofPred.mpr le_rfl
  obtain ⟨α, hα_pos, hα⟩ := exists_pos_quad_lower_bound_on_isCompact hT hOmega hli hK_comp
    ⟨c₀, hc₀_mem⟩
  obtain ⟨c_star, hc_min⟩ := (existsUnique_tvMapObjective_minimizer hT hγ hOmega hli K_stack hΓ
    y_stack).exists
  let d_seq : ℕ → ℝ := fun j ↦ (c (j + 1) - c j) ⬝ᵥ (c (j + 1) - c j)
  have hd_nonneg : ∀ j, 0 ≤ d_seq j := fun j ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hd_le_J : ∀ j, 2⁻¹ * (γ * α) * d_seq j ≤ J (c j) - J (c (j + 1)) := fun j ↦ by
    have hdec := tvMapObjective_laggedDiffStep_add_quad_le hT hγ hOmega hli K_stack hΓ y_stack
      (c j)
    have hmem : c j ∈ {w : Fin Nc → ℝ | J w ≤ J c₀} :=
      laggedDiffIter_mem_sublevel hT hγ hOmega hli K_stack hΓ y_stack c₀ j
    have h1 : 0 ≤ (c (j + 1) - c j) ⬝ᵥ
        ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack) *ᵥ (c (j + 1) - c j)) := by
      have hpsd : (K_stackᵀ * Γ_noise_stack⁻¹ * K_stack).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hΓ.inv.posSemidef.conjTranspose_mul_mul_same K_stack
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg _
    have h2 : γ * (α * d_seq j) ≤
        γ * ((c (j + 1) - c j) ⬝ᵥ (laggedDiffMatrix T φ (c j) *ᵥ (c (j + 1) - c j))) :=
      mul_le_mul_of_nonneg_left (hα (c j) hmem _) hγ.le
    have hsum : γ * (α * d_seq j) ≤ (c (j + 1) - c j) ⬝ᵥ
        ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ (c j)) *ᵥ
          (c (j + 1) - c j)) := by
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2⁻¹)
    change J (c (j + 1)) + 2⁻¹ * ((c (j + 1) - c j) ⬝ᵥ
      ((K_stackᵀ * Γ_noise_stack⁻¹ * K_stack + γ • laggedDiffMatrix T φ (c j)) *ᵥ
        (c (j + 1) - c j))) ≤ J (c j) at hdec
    linarith
  have hsum_bd : ∀ N : ℕ, ∑ j ∈ Finset.range N, d_seq j ≤
      (2 / (γ * α)) * (J c₀ - J c_star) := fun N ↦ by
    have hsum_le : (2⁻¹ * (γ * α)) * ∑ j ∈ Finset.range N, d_seq j ≤
        ∑ j ∈ Finset.range N, (J (c j) - J (c (j + 1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hd_le_J j
    have htel : ∑ j ∈ Finset.range N, (J (c j) - J (c (j + 1))) = J (c 0) - J (c N) :=
      Finset.sum_range_sub' (fun j ↦ J (c j)) N
    have hJ : ∑ j ∈ Finset.range N, (J (c j) - J (c (j + 1))) ≤ J c₀ - J c_star := by
      rw [htel]
      have hminN : J c_star ≤ J (c N) := hc_min (c N)
      have hc0 : J (c 0) = J c₀ := rfl
      linarith
    have hpos : 0 < 2⁻¹ * (γ * α) := by positivity
    have hle' := hsum_le.trans hJ
    rw [← le_div_iff₀' hpos] at hle'
    refine hle'.trans_eq ?_
    field_simp
  have hd_tendsto : Tendsto d_seq atTop (𝓝 0) :=
    (summable_of_sum_range_le hd_nonneg hsum_bd).tendsto_atTop_zero
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (by simpa using hd_tendsto.sqrt)
  rw [sub_zero, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hterm := Finset.single_le_sum (f := fun l ↦ (c (j + 1) l - c j l) *
    (c (j + 1) l - c j l)) (fun l _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  change (c (j + 1) i - c j i) ^ 2 ≤ ∑ l : Fin Nc, (c (j + 1) l - c j l) * (c (j + 1) l - c j l)
  simpa only [sq] using hterm

private lemma continuous_laggedDiffStep {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) :
    Continuous (laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack) := by
  have hθ := continuous_laggedDiffMatrix hT φ
  have hinv_θ : Continuous (fun c : Fin Nc → ℝ ↦ (laggedDiffMatrix T φ c)⁻¹) :=
    continuous_iff_continuousAt.mpr fun c ↦ by
      have hdet : ContinuousAt (Ring.inverse : ℝ → ℝ) (laggedDiffMatrix T φ c).det := by
        rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from Ring.inverse_eq_inv']
        exact NormedField.continuousAt_inv.mpr
          ((posDef_laggedDiffMatrix hT hOmega hli c).det_pos.ne')
      exact (continuousAt_matrix_inv _ hdet).comp hθ.continuousAt
  have hS_cont : Continuous (fun c : Fin Nc → ℝ ↦
      K_stack * (laggedDiffMatrix T φ c)⁻¹ * K_stackᵀ + γ • Γ_noise_stack) :=
    ((continuous_const.matrix_mul hinv_θ).matrix_mul continuous_const).add continuous_const
  have hS_inv_cont : Continuous (fun c : Fin Nc → ℝ ↦
      (K_stack * (laggedDiffMatrix T φ c)⁻¹ * K_stackᵀ + γ • Γ_noise_stack)⁻¹) :=
    continuous_iff_continuousAt.mpr fun c ↦ by
      have hM : (K_stack * (laggedDiffMatrix T φ c)⁻¹ * K_stackᵀ + γ • Γ_noise_stack).PosDef := by
        have h1 : (K_stack * (laggedDiffMatrix T φ c)⁻¹ * K_stackᵀ).PosSemidef := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact (posDef_laggedDiffMatrix hT hOmega hli c).inv.posSemidef.mul_mul_conjTranspose_same
            K_stack
        exact Matrix.PosDef.posSemidef_add h1 (posDef_smul_of_posDef hΓ hγ)
      have hdet : ContinuousAt (Ring.inverse : ℝ → ℝ)
          (K_stack * (laggedDiffMatrix T φ c)⁻¹ * K_stackᵀ + γ • Γ_noise_stack).det := by
        rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from Ring.inverse_eq_inv']
        exact NormedField.continuousAt_inv.mpr hM.det_pos.ne'
      have hminv : ContinuousAt (Inv.inv : Matrix m m ℝ → Matrix m m ℝ)
          (K_stack * (laggedDiffMatrix T φ c)⁻¹ * K_stackᵀ + γ • Γ_noise_stack) :=
        continuousAt_matrix_inv _ hdet
      have hS_at : ContinuousAt (fun w : Fin Nc → ℝ ↦
          K_stack * (laggedDiffMatrix T φ w)⁻¹ * K_stackᵀ + γ • Γ_noise_stack) c :=
        ((continuous_const.matrix_mul hinv_θ).matrix_mul continuous_const).add continuous_const
          |>.continuousAt
      exact hminv.comp (f := fun w : Fin Nc → ℝ ↦
        K_stack * (laggedDiffMatrix T φ w)⁻¹ * K_stackᵀ + γ • Γ_noise_stack) hS_at
  refine Continuous.matrix_mulVec ?_ continuous_const
  exact (hinv_θ.matrix_mul continuous_const).matrix_mul hS_inv_cont

private lemma clusterPt_laggedDiffIter_eq_minimizer {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c₀ c_star x : Fin Nc → ℝ)
    (hc_star : ∀ c : Fin Nc → ℝ,
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_star ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c)
    (hx : MapClusterPt x atTop (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀)) :
    x = c_star := by
  let step := laggedDiffStep T γ φ K_stack Γ_noise_stack y_stack
  let c := laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀
  have hcont_diff : Continuous (fun w ↦ step w - w) :=
    (continuous_laggedDiffStep hT hγ hOmega hli K_stack hΓ y_stack).sub continuous_id
  obtain ⟨U, hU_le, hU_lim⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have hU_diff : Tendsto (fun j ↦ step (c j) - c j) U (𝓝 (step x - x)) :=
    (hcont_diff.continuousAt (x := x)).tendsto.comp hU_lim
  have h0 : Tendsto (fun j ↦ step (c j) - c j) U (𝓝 0) :=
    (tendsto_sub_laggedDiffIter_zero hT hγ hOmega hli K_stack hΓ y_stack c₀).mono_left hU_le
  have h_eq0 : step x - x = 0 := tendsto_nhds_unique hU_diff h0
  have hfix : step x = x := sub_eq_zero.mp h_eq0
  have hx_min := (laggedDiffStep_eq_self_iff_minimizer hT hγ hOmega hli K_stack hΓ y_stack x).mp
    hfix
  exact (strictConvexOn_tvMapObjective hT hγ hOmega hli K_stack hΓ y_stack).eq_of_isMinOn
    (fun y _ ↦ hx_min y) (fun y _ ↦ hc_star y) (Set.mem_univ x) (Set.mem_univ c_star)

/-- **Global convergence of the Bayesian lagged diffusivity iteration**: for every initial point
`c₀ : Fin Nc → ℝ`, the sequence `laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀`
converges to the unique global TV-MAP minimizer `c_star`. -/
theorem tendsto_laggedDiffIter_of_minimizer {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c₀ c_star : Fin Nc → ℝ)
    (hc_star : ∀ c : Fin Nc → ℝ,
      tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c_star ≤
        tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c) :
    Tendsto (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀) atTop (𝓝 c_star) := by
  have hK_comp := (isCompact_tvSublevel hT hγ hOmega hli K_stack hΓ y_stack c₀).2
  have hmem : ∀ᶠ j in atTop,
      laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j ∈
        {w : Fin Nc → ℝ | tvMapObjective T γ φ K_stack Γ_noise_stack y_stack w ≤
          tvMapObjective T γ φ K_stack Γ_noise_stack y_stack c₀} :=
    Eventually.of_forall fun j ↦
      laggedDiffIter_mem_sublevel hT hγ hOmega hli K_stack hΓ y_stack c₀ j
  exact hK_comp.tendsto_nhds_of_unique_mapClusterPt hmem fun x _ hx ↦
    clusterPt_laggedDiffIter_eq_minimizer hT hγ hOmega hli K_stack hΓ y_stack c₀ c_star x hc_star
      hx

/-- **Guaranteed finite termination of the sequential design inner TV stopping criterion**: for
any tolerance `0 < τ`, when `0 < T`, `0 < γ`, $\Omega$ is nonempty and bounded,
`LinearIndependent ℝ φ`, and `Γ_noise_stack.PosDef`, there exists `j : ℕ` with `1 ≤ j` such that
$|\Phi_T(c^{(j-1)}) - \Phi_T(c^{(j)})| / \Phi_T(c^{(j)}) \le \tau$. -/
theorem exists_stopping_step_smoothedTVPrior {T γ τ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    (hτ : 0 < τ) (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {φ : Fin Nc → TauCeti.W1p0 volume Omega 2} (hli : LinearIndependent ℝ φ)
    (K_stack : Matrix m (Fin Nc) ℝ) {Γ_noise_stack : Matrix m m ℝ}
    (hΓ : Γ_noise_stack.PosDef) (y_stack : m → ℝ) (c₀ : Fin Nc → ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧
      |smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (j - 1)) -
          smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j)| /
        smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ j) ≤ τ := by
  obtain ⟨c_star, hc_star, _⟩ :=
    existsUnique_tvMapObjective_minimizer hT hγ hOmega_bdd hli K_stack hΓ y_stack
  have hlim := tendsto_laggedDiffIter_of_minimizer hT hγ hOmega_bdd hli K_stack hΓ y_stack c₀ c_star
    hc_star
  have hcont_Φ : Continuous (smoothedTVPrior T φ) :=
    continuous_iff_continuousAt.mpr fun w ↦
      (hasFDerivAt_smoothedTVPrior hT hOmega_bdd φ w).continuousAt
  have hlim0 : Tendsto (fun n : ℕ ↦ smoothedTVPrior T φ
      (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ n))
      atTop (𝓝 (smoothedTVPrior T φ c_star)) :=
    (hcont_Φ.tendsto c_star).comp hlim
  have hlim1 : Tendsto (fun n : ℕ ↦ smoothedTVPrior T φ
      (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (n + 1)))
      atTop (𝓝 (smoothedTVPrior T φ c_star)) :=
    hlim0.comp (tendsto_add_atTop_nat 1)
  have hdiff0 : Tendsto (fun n : ℕ ↦
      |smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ n) -
        smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (n + 1))| /
      smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (n + 1)))
      atTop (𝓝 0) := by
    have hpos_star : smoothedTVPrior T φ c_star ≠ 0 :=
      (smoothedTVPrior_pos hT hOmega_ne hOmega_bdd φ c_star).ne'
    have hnum : Tendsto (fun n : ℕ ↦
        |smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ n) -
          smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (n + 1))|)
        atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hlim0.sub hlim1).abs
    exact (zero_div (smoothedTVPrior T φ c_star)) ▸ hnum.div hlim1 hpos_star
  obtain ⟨n, hn⟩ := (hdiff0.eventually (Metric.ball_mem_nhds 0 hτ)).exists
  refine ⟨n + 1, Nat.le_add_left 1 n, ?_⟩
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub]
  have hlt : dist (|smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ n) -
      smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (n + 1))| /
      smoothedTVPrior T φ (laggedDiffIter T γ φ K_stack Γ_noise_stack y_stack c₀ (n + 1)))
      0 < τ := Metric.mem_ball.mp hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _)
    (smoothedTVPrior_pos hT hOmega_ne hOmega_bdd φ _).le)] at hlt
  exact hlt.le

end LaggedDiffusivityIteration

/-! ### 6. Intended-Domain `W1p0` FEM Witness on the Planar Disk -/

section IntendedDomainWitness

/-- **Joint intended-domain non-vacuity witness**: on the 2D open disk $\Omega = B(0, 1/2)
\subset \mathbb{R}^2$, there exists a genuine linearly independent finite element basis $\phi :
\mathrm{Fin}\,1 \to W^{1,2}_0(\Omega)$ (built from a compactly supported smooth bump via
`TauCeti.W1p.ofTestFunctionₗ`) together with strictly positive $T, \gamma, \tau$, positive
definite noise covariance, forward matrix $K$, and measurements $y$ satisfying all boundedness,
linear-independence, and positive-definiteness hypotheses simultaneously, guaranteeing positive
TV prior, symmetric positive definite lagged diffusivity matrix $\Theta(c)$, monotone MM
descent, and finite termination. -/
theorem exists_fin2_ball_w1p0_laggedDiff_witness :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (φ : Fin 1 → TauCeti.W1p0 volume Omega 2)
      (K : Matrix (Fin 1) (Fin 1) ℝ) (Γ_noise : Matrix (Fin 1) (Fin 1) ℝ)
      (y c₀ : Fin 1 → ℝ),
      (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
      LinearIndependent ℝ φ ∧
      Γ_noise.PosDef ∧
      0 < smoothedTVPrior 1 φ c₀ ∧
      (laggedDiffMatrix 1 φ c₀).PosDef ∧
      (∃! c_star : Fin 1 → ℝ, ∀ c : Fin 1 → ℝ,
        tvMapObjective 1 1 φ K Γ_noise y c_star ≤ tvMapObjective 1 1 φ K Γ_noise y c) ∧
      (∃ j : ℕ, 1 ≤ j ∧
        |smoothedTVPrior 1 φ (laggedDiffIter 1 1 φ K Γ_noise y c₀ (j - 1)) -
            smoothedTVPrior 1 φ (laggedDiffIter 1 1 φ K Γ_noise y c₀ j)| /
          smoothedTVPrior 1 φ (laggedDiffIter 1 1 φ K Γ_noise y c₀ j) ≤ (1 / 2 : ℝ)) := by
  let Omega : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), Metric.isOpen_ball⟩
  have hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.isBounded_ball
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2)
    hOmega_ne
  let φ : Fin 1 → TauCeti.W1p0 volume Omega 2 := fun _ ↦ w
  have hw_ne : w ≠ 0 := fun h0 ↦ hw (by
    have hval : (w : TauCeti.W1p volume Omega 2) = 0 := congr_arg Subtype.val h0
    rw [hval, ← TauCeti.W1p.valueL_apply, map_zero])
  have hli : LinearIndependent ℝ φ :=
    linearIndependent_unique_iff.mpr hw_ne
  let K : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Γ_noise : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : Fin 1 → ℝ := ![1]
  let c₀ : Fin 1 → ℝ := ![0]
  refine ⟨Omega, φ, K, Γ_noise, y, c₀, hOmega_ne, hOmega_bdd, hli, Matrix.PosDef.one,
    smoothedTVPrior_pos one_pos hOmega_ne hOmega_bdd φ c₀,
    posDef_laggedDiffMatrix one_pos hOmega_bdd hli c₀,
    existsUnique_tvMapObjective_minimizer one_pos one_pos hOmega_bdd hli K Matrix.PosDef.one y,
    exists_stopping_step_smoothedTVPrior one_pos one_pos (by norm_num) hOmega_ne hOmega_bdd hli K
      Matrix.PosDef.one y c₀⟩

end IntendedDomainWitness

end Papers.arxiv_2305_19940

