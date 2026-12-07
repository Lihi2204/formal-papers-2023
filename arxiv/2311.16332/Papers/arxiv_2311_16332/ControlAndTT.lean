module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dolgov, Dante Kalise, Luca Saluzzi,
   "Statistical Proper Orthogonal Decomposition for model reduction in feedback control",
   arXiv:2311.16332, https://arxiv.org/abs/2311.16332. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16332.Defs
public import PaperLib.Optimization.Control.Riccati.ContinuousSolution
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal Control, SDRE, Tensor Trains, and Statistical POD (Sects. 2–3)

Formalizes the mathematical statements and proofs from Sections 2 and 3 of Dolgov–Kalise–Saluzzi
(`arXiv:2311.16332`) inside `namespace Papers.arxiv_2311_16332`:

1. **Product-density expectation & PMP sufficiency (Sect. 2.1)**:
   `integral_eq_integral_productDensity` and `finiteHorizonCost_le_of_pontryagin`.
2. **LQR / CARE optimality & SDRE (Sect. 2.2)**:
   `lqr_finiteHorizon_completion_of_squares`, `lqr_finiteHorizon_bolza_optimality`,
   `lqr_finiteHorizon_optimality`, `lqr_infiniteHorizon_closedLoop_cost`,
   `lqr_infiniteHorizon_optimality`, `lqr_infiniteHorizon_eq_iff`,
   `lqr_infiniteHorizon_careSolution_of_posDef`, `sdreFeedback_eq_quadAffineMinimizer`,
   `sdreFeedback_minimizes_hamiltonian`, `sdreFeedback_hamiltonian_eq_zero_of_isSdreSolution`,
   and `sdre_fin_two_witness`.
3. **Functional Tensor Train, complexity & TT-Cross recovery (Sect. 2.3)**:
   `fttEval_eq_cartesian_tt`, `ttInterpOpCount_le`, `ttCrossSample_card`,
   `fttEval_ttCrossSample_eq_mul`, `ttCross_core_unique_recovery`, and `ttCross_fin_two_witness`.
4. **Statistical POD, quadratic-bilinear ROM, reduced PMP, greedy init & Errata #2 (Sect. 3)**:
   `spod_snapshot_svd_residual`, `spod_snapshot_svd_optimal`,
   `quadBilinear_reduced_eq_reducedRhs`, `reduced_pmp_adjoint_chain_rule`,
   `greedyInitialGuess_le_left`, `greedyInitialGuess_le_right`, `greedyInitialGuess_mem`,
   `spodEnergyRatio_mono`, `errata_pod_energy_indicator_disproof`, `spodResidualRatio_anti`,
   `spodResidualRatio_eq_tail_div`, and `spodResidualRatio_min_rank_repair`.
-/

public section

namespace Papers.arxiv_2311_16332

open MeasureTheory Set
open scoped InnerProductSpace Kronecker Matrix

/-! ### Private Euclidean and Linear-Algebra Bridges -/

private lemma inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private noncomputable def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

private lemma toLpCLM_apply {d : ℕ} (x : Fin d → ℝ) : toLpCLM d x = WithLp.toLp 2 x := rfl

private noncomputable def ofLpCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.toContinuousLinearMap

private lemma ofLpCLM_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : ofLpCLM d z = z.ofLp := rfl

private lemma posDef_quad_nonneg {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) (v : Fin m → ℝ) : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
  simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg v

private lemma posDef_quad_add_le {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) (a b : Fin m → ℝ) :
    (a + b) ⬝ᵥ (R *ᵥ (a + b)) ≤ 2 * (a ⬝ᵥ (R *ᵥ a)) + 2 * (b ⬝ᵥ (R *ᵥ b)) := by
  have hneg := posDef_quad_nonneg hR (a - b)
  have hsymm : R.IsSymm := hR.isHermitian.isSymm
  have hcross : a ⬝ᵥ (R *ᵥ b) = b ⬝ᵥ (R *ᵥ a) := by
    rw [Matrix.dotProduct_mulVec, ← hsymm.eq, Matrix.vecMul_transpose, dotProduct_comm, hsymm.eq]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct, hcross] at hneg ⊢
  linarith

open scoped Matrix.Norms.L2Operator in
private lemma hasDerivAt_exp_smul_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
  have h : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
  let evalCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] (Fin d → ℝ) :=
    { toFun := fun M ↦ M *ᵥ x₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_id.matrix_mulVec continuous_const }
  simpa only [evalCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def, Matrix.mulVec_mulVec] using (evalCLM.hasFDerivAt.comp_hasDerivAt t h)

private lemma tendsto_exp_smul_mulVec_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHurwitzStable) (x₀ : Fin d → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ x₀) Filter.atTop (nhds 0) := by
  have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M *ᵥ x₀) :=
    continuous_id.matrix_mulVec continuous_const
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    (hcont.continuousAt.tendsto.comp hA.tendsto_exp_smul_atTop_zero)

open scoped Matrix.Norms.L2Operator in
private lemma integrableOn_exp_smul_quadForm {d : ℕ} {CL : Matrix (Fin d) (Fin d) ℝ}
    (hCL : CL.IsHurwitzStable) (M : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ) :
    IntegrableOn (fun t : ℝ ↦
      (NormedSpace.exp (t • CL) *ᵥ x₀) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • CL) *ᵥ x₀)))
      (Set.Ici (0 : ℝ)) := by
  have hint := hCL.transpose.integrableOn_exp_smul_mul_exp_smul_transpose M
  let qCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ x₀ ⬝ᵥ (X *ᵥ x₀)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := Continuous.dotProduct continuous_const
        (continuous_id.matrix_mulVec continuous_const) }
  refine IntegrableOn.congr_fun (qCLM.integrable_comp hint) (fun t _ ↦ ?_) measurableSet_Ici
  dsimp only [Function.comp_def, qCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk]
  have hrhs :
      x₀ ⬝ᵥ ((NormedSpace.exp (t • CLᵀ) * M * NormedSpace.exp (t • CLᵀᵀ)) *ᵥ x₀) =
        (NormedSpace.exp (t • CL) *ᵥ x₀) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • CL) *ᵥ x₀)) := by
    rw [Matrix.transpose_transpose, ← Matrix.transpose_smul, Matrix.exp_transpose,
      ← Matrix.mulVec_mulVec x₀ ((NormedSpace.exp (t • CL))ᵀ * M) (NormedSpace.exp (t • CL)),
      ← Matrix.mulVec_mulVec (NormedSpace.exp (t • CL) *ᵥ x₀) (NormedSpace.exp (t • CL))ᵀ M,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact hrhs

private lemma tendsto_intervalIntegral_of_integrableOn_Ici {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ici (0 : ℝ))) :
    Filter.Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) Filter.atTop
      (nhds (∫ t in Set.Ici (0 : ℝ), f t)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf) Filter.tendsto_id

/-! ### Section 2.1: Product-Density Expectation and PMP Sufficiency -/

section Section2_1

/-- Product-density expectation formula `𝔼[x(μ)] = ∫ m, π(m) • x(m) ∂volume` (L213–215). -/
theorem integral_eq_integral_productDensity {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ} (P : Measure Ω)
    (μ : Ω → Fin M → ℝ) (π : Fin M → ℝ → ℝ) (x : (Fin M → ℝ) → E)
    (hmap : Measure.map μ P = volume.withDensity (fun m ↦ ENNReal.ofReal (productDensity π m)))
    (hμ : AEMeasurable μ P) (hx : AEStronglyMeasurable x (Measure.map μ P))
    (hπ_meas : ∀ j : Fin M, Measurable (π j)) (hπ_nonneg : ∀ j t, 0 ≤ π j t) :
    ∫ ω, x (μ ω) ∂P = ∫ m, productDensity π m • x m ∂volume := by
  have hprod_nonneg : ∀ m : Fin M → ℝ, 0 ≤ productDensity π m := fun m ↦ by
    rw [productDensity_apply]
    exact Finset.prod_nonneg fun j _ ↦ hπ_nonneg j (m j)
  have hprod_meas : Measurable (fun m : Fin M → ℝ ↦ Real.toNNReal (productDensity π m)) := by
    refine Measurable.real_toNNReal ?_
    rw [productDensity_def]
    exact Finset.measurable_fun_prod Finset.univ fun j _ ↦
      (hπ_meas j).comp (measurable_pi_apply j)
  have hdens :
      volume.withDensity (fun m ↦ ENNReal.ofReal (productDensity π m)) =
        volume.withDensity (fun m ↦ ((Real.toNNReal (productDensity π m) : NNReal) : ENNReal)) :=
    rfl
  rw [← MeasureTheory.integral_map hμ hx, hmap, hdens,
    integral_withDensity_eq_integral_smul hprod_meas x]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hprod_nonneg m)]

/-- Mangasarian–Pontryagin global optimality for the finite-horizon optimal control problem
`finiteHorizonCost L T` with free terminal state (`p(T; μ) = 0`), specializing
`Dynamics.bolzaCost_le_of_pontryagin_free_endpoint` (eqs. `cost_finite`, `VF_finite`, `pmp`–`pmp2`).
-/
theorem finiteHorizonCost_le_of_pontryagin {d m : ℕ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Ω : Set (Fin m → ℝ)}
    {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin d → ℝ}
    {y_star : ℝ → Fin d → ℝ} {u_star : ℝ → Fin m → ℝ}
    (hadm_star : Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ z w ↦ WithLp.toLp 2 (f z.ofLp w)) (fun _ z w ↦ L z.ofLp w)
      Ω 0 T (WithLp.toLp 2 x₀) (fun t ↦ WithLp.toLp 2 (y_star t)) u_star)
    {p p' : ℝ → Fin d → ℝ} {F_p : Finset ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T))
    (hp'_int : IntervalIntegrable p' volume 0 T)
    (hp_deriv : ∀ t ∈ Set.Ioo 0 T \ (F_p : Set ℝ), HasDerivAt p (p' t) t)
    (hpT : p T = 0)
    (hmin : ∀ t ∈ Set.Ioo 0 T, ∀ w ∈ Ω,
      L (y_star t) (u_star t) + p t ⬝ᵥ f (y_star t) (u_star t) ≤
        L (y_star t) w + p t ⬝ᵥ f (y_star t) w)
    (hadj : ∀ t ∈ Set.Ioo 0 T, ∀ z : Fin d → ℝ, ∀ w ∈ Ω,
      -(p' t ⬝ᵥ (z - y_star t)) ≤
        (L z w + p t ⬝ᵥ f z w) - (L (y_star t) w + p t ⬝ᵥ f (y_star t) w))
    {y : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hadm : Dynamics.IsPiecewiseAdmissibleProcess
      (fun _ z w ↦ WithLp.toLp 2 (f z.ofLp w)) (fun _ z w ↦ L z.ofLp w)
      Ω 0 T (WithLp.toLp 2 x₀) (fun t ↦ WithLp.toLp 2 (y t)) u) :
    finiteHorizonCost L T y_star u_star ≤ finiteHorizonCost L T y u := by
  have hp_cont' : ContinuousOn (fun t ↦ WithLp.toLp 2 (p t)) (Set.Icc 0 T) :=
    (toLpCLM d).continuous.comp_continuousOn hp_cont
  have hp'_int' : IntervalIntegrable (fun t ↦ WithLp.toLp 2 (p' t)) volume 0 T :=
    ⟨(toLpCLM d).integrable_comp hp'_int.1, (toLpCLM d).integrable_comp hp'_int.2⟩
  have hp_deriv' : ∀ t ∈ Set.Ioo 0 T \ (F_p : Set ℝ),
      HasDerivAt (fun s ↦ WithLp.toLp 2 (p s)) (WithLp.toLp 2 (p' t)) t := fun t ht ↦
    (toLpCLM d).hasFDerivAt.comp_hasDerivAt t (hp_deriv t ht)
  have hmin' : ∀ t ∈ Set.Ioo 0 T, ∀ w ∈ Ω,
      Dynamics.pontryaginHamiltonian (fun _ z w ↦ WithLp.toLp 2 (f z.ofLp w))
        (fun _ z w ↦ L z.ofLp w) t (WithLp.toLp 2 (y_star t)) (WithLp.toLp 2 (p t)) (u_star t) ≤
      Dynamics.pontryaginHamiltonian (fun _ z w ↦ WithLp.toLp 2 (f z.ofLp w))
        (fun _ z w ↦ L z.ofLp w) t (WithLp.toLp 2 (y_star t)) (WithLp.toLp 2 (p t)) w := by
    intro t ht w hw
    simpa only [Dynamics.pontryaginHamiltonian_apply, inner_toLp_eq_dotProduct] using
      hmin t ht w hw
  have hadj' : ∀ t ∈ Set.Ioo 0 T, ∀ z : EuclideanSpace ℝ (Fin d), ∀ w ∈ Ω,
      -inner ℝ (WithLp.toLp 2 (p' t)) (z - WithLp.toLp 2 (y_star t)) ≤
      Dynamics.pontryaginHamiltonian (fun _ z w ↦ WithLp.toLp 2 (f z.ofLp w))
        (fun _ z w ↦ L z.ofLp w) t z (WithLp.toLp 2 (p t)) w -
      Dynamics.pontryaginHamiltonian (fun _ z w ↦ WithLp.toLp 2 (f z.ofLp w))
        (fun _ z w ↦ L z.ofLp w) t (WithLp.toLp 2 (y_star t)) (WithLp.toLp 2 (p t)) w := by
    intro t ht z w hw
    have hz : z = WithLp.toLp 2 z.ofLp := rfl
    have hsub : z - WithLp.toLp 2 (y_star t) = WithLp.toLp 2 (z.ofLp - y_star t) := by
      ext i; simp
    rw [hsub, inner_toLp_eq_dotProduct]
    simpa only [Dynamics.pontryaginHamiltonian_apply, inner_toLp_eq_dotProduct] using
      hadj t ht z.ofLp w hw
  have hterm : ∀ z : EuclideanSpace ℝ (Fin d),
      inner ℝ (WithLp.toLp 2 (p T)) (z - WithLp.toLp 2 (y_star T)) ≤
        (0 : ℝ) - (0 : ℝ) := fun z ↦ by
    have hpT0 : WithLp.toLp 2 (p T) = 0 := by rw [hpT]; ext i; simp
    simp [hpT0]
  have hbolza := Dynamics.bolzaCost_le_of_pontryagin_free_endpoint hT hadm_star hp_cont' hp'_int'
    hp_deriv' hmin' hadj' hterm hadm
  simpa only [finiteHorizonCost_eq_integral, Dynamics.bolzaCost_apply, add_zero] using hbolza

end Section2_1

/-! ### Section 2.2: LQR / CARE Optimality and SDRE -/

section Section2_2

/-- Exact finite-horizon LQR completion-of-squares cost identity along a CARE solution `P`
(eq. `are`, L267–271). -/
theorem lqr_finiteHorizon_completion_of_squares {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q P : Matrix (Fin d) (Fin d) ℝ}
    (hcare : Matrix.IsContinuousARE A B R Q P) (hR : R.PosDef)
    {y : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {T : ℝ}
    (hy : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + Matrix.careGain B R P *ᵥ y t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R P *ᵥ y t))) volume 0 T) :
    finiteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) T y u +
        y T ⬝ᵥ (P *ᵥ y T) =
      y 0 ⬝ᵥ (P *ᵥ y 0) +
        ∫ t in (0 : ℝ)..T,
          (u t + Matrix.careGain B R P *ᵥ y t) ⬝ᵥ
            (R *ᵥ (u t + Matrix.careGain B R P *ᵥ y t)) := by
  rw [finiteHorizonCost_eq_integral,
    Matrix.integral_stageCost_eq_of_isContinuousARE hcare hR hy hint_stage hint_res]
  ring

/-- Finite-horizon LQR Bolza optimality: for any CARE solution `P` (`R.PosDef`) and `[0, T]` with
`0 ≤ T`, the feedback `u_star = -careGain B R P *ᵥ y_star` minimizes the Bolza cost
`J_T + y(T)ᵀ P y(T)` over all admissible trajectories from `y 0 = x₀`. -/
theorem lqr_finiteHorizon_bolza_optimality {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q P : Matrix (Fin d) (Fin d) ℝ}
    (hcare : Matrix.IsContinuousARE A B R Q P) (hR : R.PosDef)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin d → ℝ}
    {y_star : ℝ → Fin d → ℝ} {u_star : ℝ → Fin m → ℝ}
    (hx₀_star : y_star 0 = x₀)
    (hy_star : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y_star (A *ᵥ y_star t + B *ᵥ u_star t) t)
    (hu_star : ∀ t ∈ Set.uIcc (0 : ℝ) T, u_star t = -(Matrix.careGain B R P *ᵥ y_star t))
    (hint_star : IntervalIntegrable
      (fun t ↦ y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t)) volume 0 T)
    {y : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hx₀ : y 0 = x₀)
    (hy : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + Matrix.careGain B R P *ᵥ y t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R P *ᵥ y t))) volume 0 T) :
    finiteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) T y_star u_star +
        y_star T ⬝ᵥ (P *ᵥ y_star T) ≤
      finiteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) T y u +
        y T ⬝ᵥ (P *ᵥ y T) := by
  have hres_star_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (u_star t + Matrix.careGain B R P *ᵥ y_star t) ⬝ᵥ
        (R *ᵥ (u_star t + Matrix.careGain B R P *ᵥ y_star t)) = 0 := fun t ht ↦ by
    simp [hu_star t ht]
  have hint_res_star : IntervalIntegrable
      (fun t ↦ (u_star t + Matrix.careGain B R P *ᵥ y_star t) ⬝ᵥ
        (R *ᵥ (u_star t + Matrix.careGain B R P *ᵥ y_star t))) volume 0 T :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun t ht ↦ (hres_star_zero t (Set.uIoc_subset_uIcc ht)).symm)
  have h_star := lqr_finiteHorizon_completion_of_squares hcare hR hy_star hint_star hint_res_star
  have h_int_star_zero :
      ∫ t in (0 : ℝ)..T,
        (u_star t + Matrix.careGain B R P *ᵥ y_star t) ⬝ᵥ
          (R *ᵥ (u_star t + Matrix.careGain B R P *ᵥ y_star t)) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hres_star_zero t ht]
    simp
  have h_any := lqr_finiteHorizon_completion_of_squares hcare hR hy hint_stage hint_res
  have h_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T,
      (u t + Matrix.careGain B R P *ᵥ y t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R P *ᵥ y t)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ posDef_quad_nonneg hR _
  rw [hx₀_star] at h_star
  rw [hx₀] at h_any
  linarith [h_star, h_int_star_zero, h_any, h_nonneg]

/-- Finite-horizon LQR optimality under `P.PosSemidef` and terminal condition `y T = 0`:
`finiteHorizonCost ... T y_star u_star ≤ x₀ ⬝ᵥ (P *ᵥ x₀) ≤ finiteHorizonCost ... T y u`
(eqs. `are`, L263–271). -/
theorem lqr_finiteHorizon_optimality {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q P : Matrix (Fin d) (Fin d) ℝ}
    (hcare : Matrix.IsContinuousARE A B R Q P) (hR : R.PosDef) (hP : P.PosSemidef)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : Fin d → ℝ}
    {y_star : ℝ → Fin d → ℝ} {u_star : ℝ → Fin m → ℝ}
    (hx₀_star : y_star 0 = x₀)
    (hy_star : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y_star (A *ᵥ y_star t + B *ᵥ u_star t) t)
    (hu_star : ∀ t ∈ Set.uIcc (0 : ℝ) T, u_star t = -(Matrix.careGain B R P *ᵥ y_star t))
    (hint_star : IntervalIntegrable
      (fun t ↦ y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t)) volume 0 T)
    {y : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hx₀ : y 0 = x₀) (hyT : y T = 0)
    (hy : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t)
    (hint_stage : IntervalIntegrable
      (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + Matrix.careGain B R P *ᵥ y t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R P *ᵥ y t))) volume 0 T) :
    finiteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) T y_star u_star ≤
      finiteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) T y u := by
  have hbolza := lqr_finiteHorizon_bolza_optimality hcare hR hT hx₀_star hy_star hu_star hint_star
    hx₀ hy hint_stage hint_res
  have hyT_star_nonneg : 0 ≤ y_star T ⬝ᵥ (P *ᵥ y_star T) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg (y_star T)
  have hyT_zero : y T ⬝ᵥ (P *ᵥ y T) = 0 := by simp [hyT]
  linarith

/-- **Infinite-horizon closed-loop LQR trajectory and exact cost** (Sect. 2.2, L252–271):
for any stabilizing CARE solution `P` (`Matrix.IsStabilizingCARE A B R Q P`, `R.PosDef`) and
initial state `x₀`, the closed-loop trajectory `y_star t = exp (t • (A - B K)) *ᵥ x₀` with
feedback `u_star t = -K *ᵥ y_star t` (`K = R⁻¹ Bᵀ P`) solves the linear ODE, decays to `0` as
`t → +∞`, has integrable stage cost on `[0, ∞)`, and achieves
`J_∞(u_star; x₀) = x₀ᵀ P x₀`. -/
theorem lqr_infiniteHorizon_closedLoop_cost {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q P : Matrix (Fin d) (Fin d) ℝ}
    (hcare : Matrix.IsStabilizingCARE A B R Q P) (hR : R.PosDef) (x₀ : Fin d → ℝ) :
    let K := Matrix.careGain B R P
    let CL := Matrix.careClosedLoop A B R P
    let y_star : ℝ → Fin d → ℝ := fun t ↦ NormedSpace.exp (t • CL) *ᵥ x₀
    let u_star : ℝ → Fin m → ℝ := fun t ↦ -(K *ᵥ y_star t)
    y_star 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt y_star (A *ᵥ y_star t + B *ᵥ u_star t) t) ∧
      Filter.Tendsto y_star Filter.atTop (nhds 0) ∧
      IntegrableOn
        (fun t ↦ y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t))
        (Set.Ici (0 : ℝ)) ∧
      infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y_star u_star =
        x₀ ⬝ᵥ (P *ᵥ x₀) := by
  intro K CL y_star u_star
  have hy0 : y_star 0 = x₀ := by simp [y_star]
  have hderiv : ∀ t : ℝ, HasDerivAt y_star (A *ᵥ y_star t + B *ᵥ u_star t) t := fun t ↦ by
    refine (hasDerivAt_exp_smul_mulVec CL x₀ t).congr_deriv ?_
    change CL *ᵥ y_star t = A *ᵥ y_star t + B *ᵥ (-(K *ᵥ y_star t))
    dsimp only [CL]
    rw [Matrix.careClosedLoop_def, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec (y_star t) B (B.careGain R P), Matrix.mulVec_neg, sub_eq_add_neg]
  have hlim : Filter.Tendsto y_star Filter.atTop (nhds 0) :=
    tendsto_exp_smul_mulVec_zero hcare.2 x₀
  have hint_Q : IntegrableOn (fun t ↦ y_star t ⬝ᵥ (Q *ᵥ y_star t)) (Set.Ici (0 : ℝ)) :=
    integrableOn_exp_smul_quadForm hcare.2 Q x₀
  have hint_R : IntegrableOn (fun t ↦ u_star t ⬝ᵥ (R *ᵥ u_star t)) (Set.Ici (0 : ℝ)) := by
    have hM := integrableOn_exp_smul_quadForm hcare.2 (Kᵀ * R * K) x₀
    refine hM.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
    have hrhs : y_star t ⬝ᵥ ((Kᵀ * R * K) *ᵥ y_star t) =
        (K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (K *ᵥ y_star t)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (y_star t) Kᵀ (R * K),
        ← Matrix.mulVec_mulVec (y_star t) R K, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    dsimp only [u_star]
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hrhs]
  have hint : IntegrableOn
      (fun t ↦ y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t))
      (Set.Ici (0 : ℝ)) := hint_Q.add hint_R
  have hT_lim := tendsto_intervalIntegral_of_integrableOn_Ici hint
  have hT_eq : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, (y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t))) =
        x₀ ⬝ᵥ (P *ᵥ x₀) - y_star T ⬝ᵥ (P *ᵥ y_star T) := fun T hT ↦ by
    have hIcc : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hT]; exact fun _ ht ↦ ht.1
    have hint_stage : IntervalIntegrable
        (fun t ↦ y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t)) volume 0 T :=
      (hint.mono_set hIcc).intervalIntegrable
    have hres0 : ∀ t, (u_star t + K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (u_star t + K *ᵥ y_star t)) = 0 :=
      fun t ↦ by simp [u_star]
    have hint_res : IntervalIntegrable
        (fun t ↦ (u_star t + K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (u_star t + K *ᵥ y_star t))) volume 0 T := by
      simpa only [hres0] using (intervalIntegrable_const (c := (0 : ℝ)))
    have hcomp := lqr_finiteHorizon_completion_of_squares hcare.1 hR
      (fun t _ ↦ hderiv t) hint_stage hint_res
    rw [finiteHorizonCost_eq_integral, hy0] at hcomp
    have hres_int :
        ∫ t in (0 : ℝ)..T,
          (u_star t + K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (u_star t + K *ᵥ y_star t)) = 0 := by
      simp [hres0]
    rw [hres_int, add_zero] at hcomp
    linarith
  have hquad_lim :
      Filter.Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - y_star T ⬝ᵥ (P *ᵥ y_star T)) Filter.atTop
        (nhds (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    have hq : Filter.Tendsto (fun T : ℝ ↦ y_star T ⬝ᵥ (P *ᵥ y_star T)) Filter.atTop (nhds 0) := by
      have hcont : Continuous (fun z : Fin d → ℝ ↦ z ⬝ᵥ (P *ᵥ z)) :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
        (hcont.continuousAt.tendsto.comp hlim)
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  have h_eventually_eq :
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        (y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t))) =ᶠ[Filter.atTop]
      (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - y_star T ⬝ᵥ (P *ᵥ y_star T)) :=
    Filter.eventually_atTop.mpr ⟨0, hT_eq⟩
  have hcost : infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y_star u_star =
      x₀ ⬝ᵥ (P *ᵥ x₀) := by
    rw [infiniteHorizonCost_eq_integral]
    exact tendsto_nhds_unique (hT_lim.congr' h_eventually_eq) hquad_lim
  exact ⟨hy0, hderiv, hlim, hint, hcost⟩

/-- **Infinite-horizon LQR optimality** (Sect. 2.2, L252–271): for any stabilizing CARE solution
`P` (`Matrix.IsStabilizingCARE A B R Q P`, `R.PosDef`) and any measurable stabilizing control `u`
from `y 0 = x₀` driving `y t → 0` with integrable infinite-horizon cost, the feedback
`u_star = -R⁻¹ Bᵀ P y_star` minimizes `infiniteHorizonCost` with optimal value `x₀ᵀ P x₀`. -/
theorem lqr_infiniteHorizon_optimality {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q P : Matrix (Fin d) (Fin d) ℝ}
    (hcare : Matrix.IsStabilizingCARE A B R Q P) (hR : R.PosDef) {x₀ : Fin d → ℝ}
    {y : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hx₀ : y 0 = x₀)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t)
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds 0))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))))
    (hint : IntegrableOn
      (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici (0 : ℝ))) :
    let y_star : ℝ → Fin d → ℝ :=
      fun t ↦ NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ x₀
    let u_star : ℝ → Fin m → ℝ := fun t ↦ -(Matrix.careGain B R P *ᵥ y_star t)
    infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y_star u_star =
        x₀ ⬝ᵥ (P *ᵥ x₀) ∧
      x₀ ⬝ᵥ (P *ᵥ x₀) ≤
        infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y u ∧
      infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y_star u_star ≤
        infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y u := by
  intro y_star u_star
  obtain ⟨_, _, _, _, hcost_star⟩ := lqr_infiniteHorizon_closedLoop_cost hcare hR x₀
  set K := Matrix.careGain B R P
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) := fun t ht ↦
    (hy t ht).continuousAt.continuousWithinAt
  have hT_ineq : ∀ T : ℝ, 0 ≤ T →
      x₀ ⬝ᵥ (P *ᵥ x₀) - y T ⬝ᵥ (P *ᵥ y T) ≤
        ∫ t in (0 : ℝ)..T, (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) := fun T hT ↦ by
    have hIcc_sub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
    have huIcc_sub : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hT]; exact hIcc_sub
    have hy_cont_T : ContinuousOn y (Set.Icc 0 T) := hy_cont.mono hIcc_sub
    have hQy_cont : ContinuousOn (fun t ↦ Q *ᵥ y t) (Set.Icc 0 T) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn hy_cont_T
    have hquad_y_cont : ContinuousOn (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t)) (Set.Icc 0 T) :=
      (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hy_cont_T.prodMk hQy_cont)
    have hKy_cont : ContinuousOn (fun t ↦ K *ᵥ y t) (Set.Icc 0 T) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn hy_cont_T
    have hRKy_cont : ContinuousOn (fun t ↦ R *ᵥ (K *ᵥ y t)) (Set.Icc 0 T) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn hKy_cont
    have hKyR_cont : ContinuousOn (fun t ↦ (K *ᵥ y t) ⬝ᵥ (R *ᵥ (K *ᵥ y t))) (Set.Icc 0 T) :=
      (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hKy_cont.prodMk hRKy_cont)
    have hint_T : IntegrableOn (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Icc 0 T) :=
      hint.mono_set hIcc_sub
    have hint_uRu : IntegrableOn (fun t ↦ u t ⬝ᵥ (R *ᵥ u t)) (Set.Icc 0 T) := by
      have hsub := hint_T.sub hquad_y_cont.integrableOn_Icc
      refine hsub.congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
    have hu_T : AEStronglyMeasurable u (volume.restrict (Set.Icc 0 T)) :=
      hu_meas.mono_measure (Measure.restrict_mono hIcc_sub le_rfl)
    have hKy_meas : AEStronglyMeasurable (fun t ↦ K *ᵥ y t) (volume.restrict (Set.Icc 0 T)) :=
      hKy_cont.aestronglyMeasurable measurableSet_Icc
    let res : ℝ → ℝ := fun t ↦ (u t + K *ᵥ y t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ y t))
    have hsum_meas :
        AEStronglyMeasurable (fun t ↦ u t + K *ᵥ y t) (volume.restrict (Set.Icc 0 T)) :=
      hu_T.add hKy_meas
    have hres_meas : AEStronglyMeasurable res (volume.restrict (Set.Icc 0 T)) := by
      have hR_meas : AEStronglyMeasurable (fun t ↦ R *ᵥ (u t + K *ᵥ y t))
          (volume.restrict (Set.Icc 0 T)) :=
        (continuous_const.matrix_mulVec continuous_id).comp_aestronglyMeasurable hsum_meas
      exact (continuous_fst.dotProduct continuous_snd).comp_aestronglyMeasurable
        (hsum_meas.prodMk hR_meas)
    have hint_bound : IntegrableOn
        (fun t ↦ 2 * (u t ⬝ᵥ (R *ᵥ u t)) + 2 * ((K *ᵥ y t) ⬝ᵥ (R *ᵥ (K *ᵥ y t))))
        (Set.Icc 0 T) :=
      (hint_uRu.const_mul 2).add ((hKyR_cont.integrableOn_Icc).const_mul 2)
    have hint_res_Icc : IntegrableOn res (Set.Icc 0 T) := by
      refine hint_bound.mono' hres_meas (ae_of_all _ fun t ↦ ?_)
      have h0 : 0 ≤ res t := posDef_quad_nonneg hR _
      have hle : res t ≤ 2 * (u t ⬝ᵥ (R *ᵥ u t)) + 2 * ((K *ᵥ y t) ⬝ᵥ (R *ᵥ (K *ᵥ y t))) :=
        posDef_quad_add_le hR (u t) (K *ᵥ y t)
      rw [Real.norm_of_nonneg h0]
      exact hle
    have hint_res : IntervalIntegrable res volume 0 T :=
      (hint_res_Icc.mono_set (by rw [Set.uIcc_of_le hT])).intervalIntegrable
    have hint_stage : IntervalIntegrable
        (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T :=
      (hint.mono_set huIcc_sub).intervalIntegrable
    have hcomp := lqr_finiteHorizon_completion_of_squares hcare.1 hR
      (fun t ht ↦ hy t (huIcc_sub ht)) hint_stage hint_res
    rw [finiteHorizonCost_eq_integral, hx₀] at hcomp
    have hres_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, res t :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ posDef_quad_nonneg hR _
    linarith
  have h_lhs_lim :
      Filter.Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - y T ⬝ᵥ (P *ᵥ y T)) Filter.atTop
        (nhds (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    have hcont : Continuous (fun z : Fin d → ℝ ↦ z ⬝ᵥ (P *ᵥ z)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hq : Filter.Tendsto (fun T : ℝ ↦ y T ⬝ᵥ (P *ᵥ y T)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
        (hcont.continuousAt.tendsto.comp hy_lim)
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  have h_rhs_lim := tendsto_intervalIntegral_of_integrableOn_Ici hint
  have hle : x₀ ⬝ᵥ (P *ᵥ x₀) ≤
      infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y u := by
    rw [infiniteHorizonCost_eq_integral]
    exact le_of_tendsto_of_tendsto h_lhs_lim h_rhs_lim (Filter.eventually_atTop.mpr ⟨0, hT_ineq⟩)
  exact ⟨hcost_star, hle, hcost_star.symm ▸ hle⟩

/-- **Infinite-horizon LQR uniqueness for continuous controls** (Sect. 2.2, L252–271):
for any stabilizing CARE solution `P` (`R.PosDef`) and continuous stabilizing control `u` on
`[0, ∞)` with `y 0 = x₀`, `y t → 0`, and integrable cost, `J_∞(u; x₀) = x₀ᵀ P x₀` holds if and
only if `u t = -R⁻¹ Bᵀ P y t` for all `t ≥ 0`. -/
theorem lqr_infiniteHorizon_eq_iff {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q P : Matrix (Fin d) (Fin d) ℝ}
    (hcare : Matrix.IsStabilizingCARE A B R Q P) (hR : R.PosDef) {x₀ : Fin d → ℝ}
    {y : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hx₀ : y 0 = x₀)
    (hy : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t)
    (hy_lim : Filter.Tendsto y Filter.atTop (nhds 0))
    (huc : ContinuousOn u (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn
      (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici (0 : ℝ))) :
    infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y u = x₀ ⬝ᵥ (P *ᵥ x₀) ↔
      ∀ t ∈ Set.Ici (0 : ℝ), u t = -(Matrix.careGain B R P *ᵥ y t) := by
  set K := Matrix.careGain B R P
  let res : ℝ → ℝ := fun t ↦ (u t + K *ᵥ y t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ y t))
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) := fun t ht ↦
    (hy t ht).continuousAt.continuousWithinAt
  have hres_cont_Ici : ContinuousOn res (Set.Ici (0 : ℝ)) := by
    have hsum : ContinuousOn (fun t ↦ u t + K *ᵥ y t) (Set.Ici (0 : ℝ)) :=
      huc.add ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hy_cont)
    have hRsum : ContinuousOn (fun t ↦ R *ᵥ (u t + K *ᵥ y t)) (Set.Ici (0 : ℝ)) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn hsum
    exact (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hsum.prodMk hRsum)
  have hT_eq : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T, (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t))) =
        x₀ ⬝ᵥ (P *ᵥ x₀) - y T ⬝ᵥ (P *ᵥ y T) + ∫ t in (0 : ℝ)..T, res t := fun T hT ↦ by
    have hIcc : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hT]; exact fun _ ht ↦ ht.1
    have hint_stage : IntervalIntegrable
        (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) volume 0 T :=
      (hint.mono_set hIcc).intervalIntegrable
    have hint_res : IntervalIntegrable res volume 0 T :=
      (hres_cont_Ici.mono hIcc).intervalIntegrable
    have hcomp := lqr_finiteHorizon_completion_of_squares hcare.1 hR
      (fun t ht ↦ hy t (hIcc ht)) hint_stage hint_res
    rw [finiteHorizonCost_eq_integral, hx₀] at hcomp
    linarith
  have h_rhs_lim := tendsto_intervalIntegral_of_integrableOn_Ici hint
  have h_quad_lim :
      Filter.Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - y T ⬝ᵥ (P *ᵥ y T)) Filter.atTop
        (nhds (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    have hcont : Continuous (fun z : Fin d → ℝ ↦ z ⬝ᵥ (P *ᵥ z)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hq : Filter.Tendsto (fun T : ℝ ↦ y T ⬝ᵥ (P *ᵥ y T)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
        (hcont.continuousAt.tendsto.comp hy_lim)
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  constructor
  · intro heq
    rw [infiniteHorizonCost_eq_integral] at heq
    have hI_lim : Filter.Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, res t) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto
          (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t))) -
            (x₀ ⬝ᵥ (P *ᵥ x₀) - y T ⬝ᵥ (P *ᵥ y T))) Filter.atTop (nhds 0) := by
        simpa only [heq, sub_self] using h_rhs_lim.sub h_quad_lim
      refine hsub.congr' (Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
      linarith [hT_eq T hT]
    have hI_zero : ∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, res t = 0 := fun T hT ↦ by
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, res t :=
        intervalIntegral.integral_nonneg hT.le fun t _ ↦ posDef_quad_nonneg hR _
      have hle0 : ∫ t in (0 : ℝ)..T, res t ≤ 0 := by
        refine ge_of_tendsto hI_lim (Filter.eventually_atTop.mpr ⟨T, fun T' hTT' ↦ ?_⟩)
        have hI0T : IntervalIntegrable res volume 0 T :=
          (hres_cont_Ici.mono (by
            rw [Set.uIcc_of_le hT.le]; exact fun _ ht ↦ ht.1)).intervalIntegrable
        have hITT' : IntervalIntegrable res volume T T' :=
          (hres_cont_Ici.mono (by
            rw [Set.uIcc_of_le hTT']; exact fun _ ht ↦ le_trans hT.le ht.1)).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hI0T hITT'
        have hnonneg_tail : 0 ≤ ∫ t in T..T', res t :=
          intervalIntegral.integral_nonneg hTT' fun t _ ↦ posDef_quad_nonneg hR _
        linarith
      linarith
    intro t ht
    set T := max (t + 1) 1
    have hTpos : 0 < T := by positivity
    have hIcc_sub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ h ↦ h.1
    have hres_cont_T : ContinuousOn res (Set.Icc 0 T) := hres_cont_Ici.mono hIcc_sub
    have hae : res =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hTpos.le
        (Filter.Eventually.of_forall fun τ ↦ posDef_quad_nonneg hR _)
        (hres_cont_T.intervalIntegrable_of_Icc hTpos.le)).mp (hI_zero T hTpos)
    have hIoo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
    have heq_Icc : Set.EqOn res 0 (Set.Icc 0 T) :=
      (Measure.eqOn_open_of_ae_eq hIoo isOpen_Ioo (hres_cont_T.mono Set.Ioo_subset_Icc_self)
        continuousOn_const).of_subset_closure hres_cont_T continuousOn_const
        Set.Ioo_subset_Icc_self (by rw [closure_Ioo hTpos.ne])
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, le_trans (by linarith) (le_max_left _ _)⟩
    have hvec0 : u t + K *ᵥ y t = 0 := hR.mulVec_injective (by
      simpa only [Matrix.mulVec_zero] using
        hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [res] using heq_Icc ht_Icc))
    exact eq_neg_of_add_eq_zero_left hvec0
  · intro hu
    have hev : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t))) =ᶠ[Filter.atTop]
        (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - y T ⬝ᵥ (P *ᵥ y T)) := by
      refine Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩
      have hres_int : ∫ t in (0 : ℝ)..T, res t = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, res t = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            have ht0 : t ∈ Set.Ici (0 : ℝ) := by rw [Set.uIcc_of_le hT] at ht; exact ht.1
            simp [res, hu t ht0]
        rw [hcongr, intervalIntegral.integral_zero]
      linarith [hT_eq T hT, hres_int]
    rw [infiniteHorizonCost_eq_integral]
    exact tendsto_nhds_unique (h_rhs_lim.congr' hev) h_quad_lim

/-- **Infinite-horizon LQR existence, uniqueness, and feedback optimality under `Q.PosDef`,
`R.PosDef`, and stabilizability** (Sect. 2.2, eq. `are`, L252–271):
`P := Matrix.careSolution A B R Q` is the unique positive-definite CARE solution, is stabilizing,
yields optimal feedback `Matrix.careOptimalFeedback A B R Q *ᵥ y = -(R⁻¹ * Bᵀ * P) *ᵥ y`, and
minimizes `infiniteHorizonCost` with optimal value `x₀ᵀ P x₀`. -/
theorem lqr_infiniteHorizon_careSolution_of_posDef {d m : ℕ}
    {A Q : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : Matrix.IsContinuousStabilizable A B)
    (x₀ : Fin d → ℝ) :
    let P := Matrix.careSolution A B R Q
    let y_star : ℝ → Fin d → ℝ :=
      fun t ↦ NormedSpace.exp (t • Matrix.careClosedLoop A B R P) *ᵥ x₀
    let u_star : ℝ → Fin m → ℝ := fun t ↦ Matrix.careOptimalFeedback A B R Q *ᵥ y_star t
    P.PosDef ∧
      Matrix.IsStabilizingCARE A B R Q P ∧
      (∀ P' : Matrix (Fin d) (Fin d) ℝ, P'.PosDef → Matrix.IsContinuousARE A B R Q P' → P' = P) ∧
      (∀ z : Fin d → ℝ,
        Matrix.careOptimalFeedback A B R Q *ᵥ z = -(R⁻¹ * Bᵀ * P) *ᵥ z) ∧
      infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y_star u_star =
        x₀ ⬝ᵥ (P *ᵥ x₀) ∧
      (∀ y : ℝ → Fin d → ℝ, ∀ u : ℝ → Fin m → ℝ,
        y 0 = x₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t) →
        Filter.Tendsto y Filter.atTop (nhds 0) →
        AEStronglyMeasurable u (volume.restrict (Set.Ici (0 : ℝ))) →
        IntegrableOn (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici (0 : ℝ)) →
        infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y_star u_star ≤
          infiniteHorizonCost (fun z w ↦ z ⬝ᵥ (Q *ᵥ z) + w ⬝ᵥ (R *ᵥ w)) y u) := by
  intro P y_star u_star
  have hP_pos : P.PosDef := Matrix.posDef_careSolution hQ hR hstab
  have hP_stab : Matrix.IsStabilizingCARE A B R Q P :=
    Matrix.isStabilizingCARE_careSolution hQ hR hstab
  have huniq : ∀ P' : Matrix (Fin d) (Fin d) ℝ,
      P'.PosDef → Matrix.IsContinuousARE A B R Q P' → P' = P := by
    intro P' hP' hcare'
    have hstab' : Matrix.IsStabilizingCARE A B R Q P' :=
      (Matrix.existsUnique_posDef_isContinuousARE_of_posDef hQ hR hstab).2 P' hP' hcare'
    exact Matrix.eq_of_isStabilizingCARE hR.isHermitian.isSymm hstab' hP_stab
  have hfb : ∀ z : Fin d → ℝ,
      Matrix.careOptimalFeedback A B R Q *ᵥ z = -(R⁻¹ * Bᵀ * P) *ᵥ z := fun z ↦ by
    rw [Matrix.careOptimalFeedback_eq]
  have hu_eq : (fun t ↦ -(Matrix.careGain B R P *ᵥ y_star t)) = u_star := by
    funext t
    dsimp only [u_star]
    rw [Matrix.careOptimalFeedback_def, Matrix.neg_mulVec]
  obtain ⟨_, _, _, _, hcost_star⟩ := lqr_infiniteHorizon_closedLoop_cost hP_stab hR x₀
  rw [hu_eq] at hcost_star
  refine ⟨hP_pos, hP_stab, huniq, hfb, hcost_star, fun y u hx₀ hy hlim hu_meas hint ↦ ?_⟩
  obtain ⟨_, _, hle⟩ := lqr_infiniteHorizon_optimality hP_stab hR hx₀ hy hlim hu_meas hint
  rwa [hu_eq] at hle

/-- For frozen state `y`, `sdreFeedback B R P y` equals the unconstrained quadratic HJB minimizer
`Matrix.quadAffineMinimizer (B y) R ((2 : ℝ) • (P y *ᵥ y))` (eq. `control_sdre_feed`, L274). -/
theorem sdreFeedback_eq_quadAffineMinimizer {d m : ℕ}
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) :
    sdreFeedback B R P y = Matrix.quadAffineMinimizer (B y) R ((2 : ℝ) • (P y *ᵥ y)) := by
  rw [sdreFeedback_apply, Matrix.quadAffineMinimizer_two_smul_mulVec]

/-- At any state `y` with `R.PosDef`, `sdreFeedback B R P y` minimizes the frozen-state quadratic
HJB Hamiltonian `u ↦ ((A y *ᵥ y + B y *ᵥ u) ⬝ᵥ (2 • (P y *ᵥ y))) + y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u)`.
-/
theorem sdreFeedback_minimizes_hamiltonian {d m : ℕ}
    (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (Q : Matrix (Fin d) (Fin d) ℝ)
    (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) (u : Fin m → ℝ) :
    Matrix.quadAffineHamiltonian (A y *ᵥ y) (B y) (y ⬝ᵥ (Q *ᵥ y)) R ((2 : ℝ) • (P y *ᵥ y))
        (sdreFeedback B R P y) ≤
      Matrix.quadAffineHamiltonian (A y *ᵥ y) (B y) (y ⬝ᵥ (Q *ᵥ y)) R ((2 : ℝ) • (P y *ᵥ y))
        u := by
  rw [sdreFeedback_eq_quadAffineMinimizer]
  exact Matrix.quadAffineHamiltonian_minimizer_le (A y *ᵥ y) (B y) (y ⬝ᵥ (Q *ᵥ y)) hR
    ((2 : ℝ) • (P y *ᵥ y)) u

/-- When `IsSdreSolution A B R Q P` and `R.PosDef`, the frozen-state HJB Hamiltonian vanishes at
`sdreFeedback B R P y` (eqs. `control_sdre_feed`–`sdre`, L274–282). -/
theorem sdreFeedback_hamiltonian_eq_zero_of_isSdreSolution {d m : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) {Q : Matrix (Fin d) (Fin d) ℝ}
    {P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hsdre : IsSdreSolution A B R Q P) (y : Fin d → ℝ) :
    Matrix.quadAffineHamiltonian (A y *ᵥ y) (B y) (y ⬝ᵥ (Q *ᵥ y)) R ((2 : ℝ) • (P y *ᵥ y))
        (sdreFeedback B R P y) = 0 := by
  obtain ⟨hPsymm, hres⟩ := isSdreSolution_iff.mp hsdre y
  rw [sdreFeedback_eq_quadAffineMinimizer,
    Matrix.quadAffineHamiltonian_minimizer (A y *ᵥ y) (B y) (y ⬝ᵥ (Q *ᵥ y)) hR,
    Matrix.reducedHamiltonian_two_smul_eq_careResidual (A y) (B y) R Q hPsymm y,
    hres, Matrix.zero_mulVec, dotProduct_zero]

/-- Joint non-vacuity witness for `IsSdreSolution` on `Fin 2` with non-constant state-dependent
`A y = diagonal ![-(1 + y 0 ^ 2), -(2 + y 1 ^ 2)]`, `B _ = 1`, `Q = 1`, `R = 1`, and explicit
positive-definite `P y` (Sect. 2.2). -/
theorem sdre_fin_two_witness :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ Matrix.diagonal ![-(1 + y 0 ^ 2), -(2 + y 1 ^ 2)]
    let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
      Matrix.diagonal ![-(1 + y 0 ^ 2) + Real.sqrt ((1 + y 0 ^ 2) ^ 2 + 1),
        -(2 + y 1 ^ 2) + Real.sqrt ((2 + y 1 ^ 2) ^ 2 + 1)]
    A ![0, 0] ≠ A ![1, 0] ∧ IsSdreSolution A B R Q P ∧ ∀ y, (P y).PosDef := by
  dsimp only
  have hAne : Matrix.diagonal ![-(1 + (![0, 0] : Fin 2 → ℝ) 0 ^ 2),
      -(2 + (![0, 0] : Fin 2 → ℝ) 1 ^ 2)] ≠
      Matrix.diagonal ![-(1 + (![1, 0] : Fin 2 → ℝ) 0 ^ 2),
      -(2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2)] := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  have hpos_scalar : ∀ a : ℝ, 0 < -a + Real.sqrt (a ^ 2 + 1) := fun a ↦ by
    have hlt : |a| < Real.sqrt (a ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith)
    linarith [le_abs_self a]
  have hquad_scalar : ∀ a : ℝ,
      let p := -a + Real.sqrt (a ^ 2 + 1)
      (-a) * p + p * (-a) - p * p + 1 = 0 := fun a ↦ by
    have hsq : Real.sqrt (a ^ 2 + 1) ^ 2 = a ^ 2 + 1 :=
      Real.sq_sqrt (by positivity)
    dsimp only
    linear_combination -hsq
  have hsdre : IsSdreSolution
      (fun y : Fin 2 → ℝ ↦ Matrix.diagonal ![-(1 + y 0 ^ 2), -(2 + y 1 ^ 2)])
      (fun _ : Fin 2 → ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1
      (fun y : Fin 2 → ℝ ↦ Matrix.diagonal ![-(1 + y 0 ^ 2) + Real.sqrt ((1 + y 0 ^ 2) ^ 2 + 1),
        -(2 + y 1 ^ 2) + Real.sqrt ((2 + y 1 ^ 2) ^ 2 + 1)]) := by
    rw [isSdreSolution_iff]
    intro y
    refine ⟨Matrix.isSymm_diagonal _, ?_⟩
    rw [Matrix.careResidual_def]
    have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by simp
    rw [h1inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_one,
        Matrix.mul_one, Matrix.diagonal_transpose, Matrix.diagonal_apply, Fin.sum_univ_two,
        Fin.isValue] <;>
      norm_num
    · have h0 := hquad_scalar (1 + y 0 ^ 2)
      dsimp only at h0
      linarith
    · have h1 := hquad_scalar (2 + y 1 ^ 2)
      dsimp only at h1
      linarith
  have hPos : ∀ y : Fin 2 → ℝ,
      (Matrix.diagonal ![-(1 + y 0 ^ 2) + Real.sqrt ((1 + y 0 ^ 2) ^ 2 + 1),
        -(2 + y 1 ^ 2) + Real.sqrt ((2 + y 1 ^ 2) ^ 2 + 1)]).PosDef := fun y ↦ by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact hpos_scalar (1 + y 0 ^ 2)
    · exact hpos_scalar (2 + y 1 ^ 2)
  exact ⟨hAne, hsdre, hPos⟩

end Section2_2

/-! ### Section 2.3: Functional Tensor Trains, Complexity, and TT-Cross Recovery -/

section Section2_3

/-- Equivalence between Functional Tensor Train evaluation and the Cartesian basis expansion over
the discrete TT tensor `H.eval` (eqs. `eq:ftt`–`eq:discr-tt`, L293–315). -/
theorem fttEval_eq_cartesian_tt {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TensorTrain.TTDecomposition d n r R)
    (x : (p : Fin d) → X p) :
    TensorTrain.fttEval Φ H x =
      ∑ i : (p : Fin d) → Fin (n p), H.eval i * ∏ p : Fin d, Φ p (i p) (x p) :=
  TensorTrain.fttEval_eq_sum_eval_mul_prod Φ H x

/-- `O(d * nMax * rMax ^ 2)` arithmetic operation count bound for evaluating a Functional Tensor
Train surrogate (L319). -/
theorem ttInterpOpCount_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {nMax rMax : ℕ}
    (hn : ∀ p : Fin d, n p ≤ nMax) (hr : ∀ k : Fin (d + 1), r k ≤ rMax) :
    ttInterpOpCount d n r ≤ 2 * d * nMax * rMax ^ 2 := by
  rw [ttInterpOpCount_def]
  calc 2 * TensorTrain.storageCount d n r
      ≤ 2 * (d * nMax * rMax ^ 2) :=
        Nat.mul_le_mul_left 2 (TensorTrain.storageCount_le_mul_sq hn hr)
    _ = 2 * d * nMax * rMax ^ 2 := by ring

/-- Cardinality of the TT-Cross fiber sampling set `X_{<k} × X_k × X_{>k}` equals `r_{k-1} n_k r_k`,
matching the number of unknowns in core `k` (L324). -/
theorem ttCrossSample_card {d : ℕ} (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (k : Fin d) :
    Fintype.card (Fin (r k.castSucc) × Fin (n k) × Fin (r k.succ)) =
      r k.castSucc * n k * r k.succ := by
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

/-- Exact multilinear contraction identity for `fttEval Φ H` on the TT-Cross fiber sample
`ttCrossSample k leftPts midPts rightPts α s β` (L325–329). -/
theorem fttEval_ttCrossSample_eq_mul {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H : TensorTrain.TTDecomposition d n r R)
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p) (α : Fin (r k.castSucc)) (s : Fin (n k))
    (β : Fin (r k.succ)) :
    let L : Fin (r k.castSucc) → Fin (r k.castSucc) → R :=
      fun α' γ₀ ↦ TensorTrain.fttPrefixMat Φ H k.1 k.2.le (leftPts α') ⟨0, NeZero.pos (r 0)⟩ γ₀
    let Φ_mat : Fin (n k) → Fin (n k) → R := fun s' i ↦ Φ k i (midPts s')
    let R_mat : Fin (r k.succ) → Fin (r k.succ) → R :=
      fun γ₁ β' ↦
        TensorTrain.fttSuffixMat Φ H (k.1 + 1) k.2 (rightPts β') γ₁ ⟨0, NeZero.pos (r (Fin.last d))⟩
    TensorTrain.fttEval Φ H (ttCrossSample k leftPts midPts rightPts α s β) =
      ∑ γ₀ : Fin (r k.castSucc), ∑ γ₁ : Fin (r k.succ),
        L α γ₀ * (∑ i : Fin (n k), H.cores k γ₀ i γ₁ * Φ_mat s i) * R_mat γ₁ β := by
  dsimp only
  let x := ttCrossSample k leftPts midPts rightPts α s β
  have hpref : TensorTrain.fttPrefixMat Φ H k.1 k.2.le x =
      TensorTrain.fttPrefixMat Φ H k.1 k.2.le (leftPts α) :=
    TensorTrain.fttPrefixMat_eq_of_eq_lt Φ H k.1 k.2.le fun q hq ↦
      ttCrossSample_of_lt k leftPts midPts rightPts α s β hq
  have hsuf : TensorTrain.fttSuffixMat Φ H (k.1 + 1) k.2 x =
      TensorTrain.fttSuffixMat Φ H (k.1 + 1) k.2 (rightPts β) :=
    TensorTrain.fttSuffixMat_eq_of_eq_ge Φ H (k.1 + 1) k.2 fun q hq ↦
      ttCrossSample_of_gt k leftPts midPts rightPts α s β (Nat.lt_of_succ_le hq)
  have hmid : x k = midPts s := ttCrossSample_self k leftPts midPts rightPts α s β
  rw [TensorTrain.fttEval_eq_prefix_core_suffix Φ H k x, hpref, hsuf, hmid]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, TensorTrain.fttCoreSlice_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun γ₁ _ ↦ ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma fttPrefixMat_eq_of_cores_eq {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H H' : TensorTrain.TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (hcores : ∀ q : Fin d, q.1 < k → H.cores q = H'.cores q)
    (x : (p : Fin d) → X p) :
    TensorTrain.fttPrefixMat Φ H k hk x = TensorTrain.fttPrefixMat Φ H' k hk x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TensorTrain.fttPrefixMat_succ, TensorTrain.fttPrefixMat_succ,
      ih (Nat.le_of_succ_le hk) fun q hq ↦ hcores q (Nat.lt_succ_of_lt hq)]
    congr 1
    ext α β
    simp only [TensorTrain.fttCoreSlice_apply, hcores ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma fttSuffixMat_eq_of_cores_eq {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H H' : TensorTrain.TTDecomposition d n r R)
    (k : ℕ) (hk : k ≤ d) (hcores : ∀ q : Fin d, k ≤ q.1 → H.cores q = H'.cores q)
    (x : (p : Fin d) → X p) :
    TensorTrain.fttSuffixMat Φ H k hk x = TensorTrain.fttSuffixMat Φ H' k hk x := by
  have hind : ∀ (m : ℕ) (j : ℕ) (hj : j ≤ d), d - j = m →
      (∀ q : Fin d, j ≤ q.1 → H.cores q = H'.cores q) →
      TensorTrain.fttSuffixMat Φ H j hj x = TensorTrain.fttSuffixMat Φ H' j hj x := by
    intro m
    induction m with
    | zero =>
      intro j hj hm _
      have hjd : j = d := by omega
      subst hjd
      rw [TensorTrain.fttSuffixMat_last, TensorTrain.fttSuffixMat_last]
    | succ m ih =>
      intro j hj hm hc
      have hjlt : j < d := by omega
      rw [TensorTrain.fttSuffixMat_of_lt Φ H j hjlt x,
        TensorTrain.fttSuffixMat_of_lt Φ H' j hjlt x]
      congr 1
      · ext α β
        simp only [TensorTrain.fttCoreSlice_apply, hc ⟨j, hjlt⟩ le_rfl]
      · exact ih (j + 1) hjlt (by omega) fun q hq ↦ hc q (Nat.le_of_succ_le hq)
  exact hind (d - k) k hk rfl hcores

/-- **Exact TT-Cross core recovery**: if the left prefix evaluation matrix `L`, univariate basis
interpolation matrix `Φ_mat`, and right suffix evaluation matrix `R_mat` are invertible (unit
determinants), and two TT decompositions `H, H'` share all other cores `q ≠ k` and match on all
`ttCrossSample k leftPts midPts rightPts α s β`, then `H.cores k = H'.cores k` (L325–329). -/
theorem ttCross_core_unique_recovery {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [CommRing R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (Φ : (p : Fin d) → Fin (n p) → X p → R) (H H' : TensorTrain.TTDecomposition d n r R)
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p)
    (hL : IsUnit (Matrix.of (fun α γ₀ ↦
      TensorTrain.fttPrefixMat Φ H k.1 k.2.le (leftPts α) ⟨0, NeZero.pos (r 0)⟩ γ₀)).det)
    (hΦ : IsUnit (Matrix.of (fun s i ↦ Φ k i (midPts s))).det)
    (hR : IsUnit (Matrix.of (fun γ₁ β ↦
      TensorTrain.fttSuffixMat Φ H (k.1 + 1) k.2 (rightPts β) γ₁
        ⟨0, NeZero.pos (r (Fin.last d))⟩)).det)
    (hother : ∀ q : Fin d, q ≠ k → H.cores q = H'.cores q)
    (hmatch : ∀ α s β,
      TensorTrain.fttEval Φ H (ttCrossSample k leftPts midPts rightPts α s β) =
        TensorTrain.fttEval Φ H' (ttCrossSample k leftPts midPts rightPts α s β)) :
    H.cores k = H'.cores k := by
  let L : Matrix (Fin (r k.castSucc)) (Fin (r k.castSucc)) R :=
    Matrix.of fun α γ₀ ↦
      TensorTrain.fttPrefixMat Φ H k.1 k.2.le (leftPts α) ⟨0, NeZero.pos (r 0)⟩ γ₀
  let Φ_mat : Matrix (Fin (n k)) (Fin (n k)) R := Matrix.of fun s i ↦ Φ k i (midPts s)
  let R_mat : Matrix (Fin (r k.succ)) (Fin (r k.succ)) R :=
    Matrix.of fun γ₁ β ↦
      TensorTrain.fttSuffixMat Φ H (k.1 + 1) k.2 (rightPts β) γ₁ ⟨0, NeZero.pos (r (Fin.last d))⟩
  have hL_eq : ∀ α',
      TensorTrain.fttPrefixMat Φ H' k.1 k.2.le (leftPts α') =
        TensorTrain.fttPrefixMat Φ H k.1 k.2.le (leftPts α') := fun α' ↦
    (fttPrefixMat_eq_of_cores_eq Φ H H' k.1 k.2.le
      (fun q hq ↦ hother q (fun h ↦ by subst h; omega)) (leftPts α')).symm
  have hR_eq : ∀ β',
      TensorTrain.fttSuffixMat Φ H' (k.1 + 1) k.2 (rightPts β') =
        TensorTrain.fttSuffixMat Φ H (k.1 + 1) k.2 (rightPts β') := fun β' ↦
    (fttSuffixMat_eq_of_cores_eq Φ H H' (k.1 + 1) k.2
      (fun q hq ↦ hother q (fun h ↦ by subst h; omega)) (rightPts β')).symm
  have hmat_entry : ∀ (T : TensorTrain.TTDecomposition d n r R) α s β,
      ((L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (T.cores k) * R_mat) (α, s) β =
        ∑ γ₀ : Fin (r k.castSucc), ∑ γ₁ : Fin (r k.succ),
          L α γ₀ * (∑ i : Fin (n k), T.cores k γ₀ i γ₁ * Φ_mat s i) * R_mat γ₁ β := by
    intro T α s β
    rw [Matrix.mul_apply, TensorTrain.kronecker_mul_coreLeftMat]
    simp only [TensorTrain.coreLeftMat_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmat_eq :
      (L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (H.cores k) * R_mat =
        (L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (H'.cores k) * R_mat := by
    ext ⟨α, s⟩ β
    rw [hmat_entry H α s β, hmat_entry H' α s β]
    have h1 := fttEval_ttCrossSample_eq_mul Φ H k leftPts midPts rightPts α s β
    have h2 := fttEval_ttCrossSample_eq_mul Φ H' k leftPts midPts rightPts α s β
    dsimp only at h1 h2
    simp_rw [hL_eq, hR_eq] at h2
    dsimp only [L, Φ_mat, R_mat]
    simp only [Matrix.of_apply]
    exact h1.symm.trans ((hmatch α s β).trans h2)
  have hL' : IsUnit L.det := hL
  have hΦ' : IsUnit Φ_mat.det := hΦ
  have hR' : IsUnit R_mat.det := hR
  have hcancel_R :
      (L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (H.cores k) =
        (L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (H'.cores k) := by
    have hmul := congrArg (· * R_mat⁻¹) hmat_eq
    rwa [Matrix.mul_assoc ((L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (H.cores k)) R_mat R_mat⁻¹,
      Matrix.mul_assoc ((L ⊗ₖ Φ_mat) * TensorTrain.coreLeftMat (H'.cores k)) R_mat R_mat⁻¹,
      Matrix.mul_nonsing_inv _ hR', Matrix.mul_one, Matrix.mul_one] at hmul
  have h1k1 :
      (1 : Matrix (Fin (r k.castSucc)) (Fin (r k.castSucc)) R) ⊗ₖ
          (1 : Matrix (Fin (n k)) (Fin (n k)) R) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [Matrix.one_apply, hac, hbd]
  have hcore_eq :
      TensorTrain.coreLeftMat (H.cores k) = TensorTrain.coreLeftMat (H'.cores k) := by
    have hmul := congrArg ((L⁻¹ ⊗ₖ Φ_mat⁻¹) * ·) hcancel_R
    simpa only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      Matrix.nonsing_inv_mul _ hL', Matrix.nonsing_inv_mul _ hΦ', h1k1, Matrix.one_mul] using hmul
  funext α i β
  simpa only [TensorTrain.coreLeftMat_apply] using congr_fun (congr_fun hcore_eq (α, i)) β

/-- Concrete non-vacuity witness on `d = 2` with bond ranks `[1, 2, 1]` where `L`, `Φ_mat`, and
`R_mat` are all invertible (unit determinants) and TT-Cross uniquely recovers core `0`. -/
theorem ttCross_fin_two_witness :
    ∃ (Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ)
      (r : Fin 3 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 2)))
      (H : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) r ℝ)
      (leftPts : Fin (r (0 : Fin 2).castSucc) → (p : Fin 2) → ℝ) (midPts : Fin 2 → ℝ)
      (rightPts : Fin (r (0 : Fin 2).succ) → (p : Fin 2) → ℝ),
      r = ![1, 2, 1] ∧
      IsUnit (Matrix.of (fun α γ₀ ↦
        TensorTrain.fttPrefixMat Φ H (0 : Fin 2).1 (0 : Fin 2).2.le (leftPts α)
          ⟨0, NeZero.pos (r 0)⟩ γ₀)).det ∧
      IsUnit (Matrix.of (fun s i ↦ Φ 0 i (midPts s))).det ∧
      IsUnit (Matrix.of (fun γ₁ β ↦
        TensorTrain.fttSuffixMat Φ H ((0 : Fin 2).1 + 1) (0 : Fin 2).2 (rightPts β) γ₁
          ⟨0, NeZero.pos (r (Fin.last 2))⟩)).det ∧
      (∀ H' : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) r ℝ,
        (∀ q : Fin 2, q ≠ 0 → H.cores q = H'.cores q) →
        (∀ α s β,
          TensorTrain.fttEval Φ H
              (ttCrossSample (n := fun _ ↦ 2) (r := r) 0 leftPts midPts rightPts α s β) =
            TensorTrain.fttEval Φ H'
              (ttCrossSample (n := fun _ ↦ 2) (r := r) 0 leftPts midPts rightPts α s β)) →
        H.cores 0 = H'.cores 0) := by
  let r : Fin 3 → ℕ := ![1, 2, 1]
  have hne0 : NeZero (r 0) := ⟨by decide⟩
  have hne2 : NeZero (r (Fin.last 2)) := ⟨by decide⟩
  let Φ : (p : Fin 2) → Fin 2 → ℝ → ℝ := fun _ i t ↦ if i = 0 then 1 else t
  let H : TensorTrain.TTDecomposition 2 (fun _ ↦ 2) r ℝ :=
    { cores := fun p α s β ↦
        if p = 0 then (if s.1 = β.1 then 1 else 0)
        else (if α.1 = s.1 then 1 else 0) }
  let leftPts : Fin (r (0 : Fin 2).castSucc) → (p : Fin 2) → ℝ := fun _ _ ↦ 0
  let midPts : Fin 2 → ℝ := ![0, 1]
  let rightPts : Fin (r (0 : Fin 2).succ) → (p : Fin 2) → ℝ := fun β _ ↦ if β.1 = 0 then 0 else 1
  have hL_eq : Matrix.of (fun (α : Fin 1) (γ₀ : Fin 1) ↦
      TensorTrain.fttPrefixMat Φ H (0 : Fin 2).1 (0 : Fin 2).2.le (leftPts α)
        ⟨0, NeZero.pos (r 0)⟩ γ₀) = 1 := by
    ext α γ₀
    fin_cases α; fin_cases γ₀
    have h1 : (1 : Matrix (Fin (r ⟨0, Nat.zero_lt_succ 2⟩))
        (Fin (r ⟨0, Nat.zero_lt_succ 2⟩)) ℝ) ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r 0)⟩ = 1 :=
      Matrix.one_apply_eq _
    change TensorTrain.fttPrefixMat Φ H 0 (Nat.zero_le 2) (leftPts ⟨0, Nat.zero_lt_one⟩)
      ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r 0)⟩ = 1
    rw [TensorTrain.fttPrefixMat_zero]
    exact h1
  have hΦ_eq : Matrix.of (fun s i ↦ Φ 0 i (midPts s)) = Matrix.of ![![1, 0], ![1, 1]] := by
    ext s i; fin_cases s <;> fin_cases i <;> simp [Φ, midPts]
  have hR_entry : ∀ (γ₁ : Fin (r ⟨1, by decide⟩)) (β : Fin (r (0 : Fin 2).succ)),
      TensorTrain.fttSuffixMat Φ H ((0 : Fin 2).1 + 1) (0 : Fin 2).2 (rightPts β) γ₁
        ⟨0, NeZero.pos (r (Fin.last 2))⟩ =
      ∑ s : Fin 2, Φ ⟨1, by decide⟩ s (rightPts β ⟨1, by decide⟩) *
        H.cores ⟨1, by decide⟩ γ₁ s ⟨0, NeZero.pos (r (Fin.last 2))⟩ := by
    intro γ₁ β
    change TensorTrain.fttSuffixMat Φ H 1 (by decide) (rightPts β) γ₁
      ⟨0, NeZero.pos (r (Fin.last 2))⟩ = _
    rw [TensorTrain.fttSuffixMat_of_lt Φ H 1 (by decide) (rightPts β),
      TensorTrain.fttSuffixMat_last, Matrix.mul_one, TensorTrain.fttCoreSlice_apply]
  have hR_eq : Matrix.of (fun (γ₁ : Fin 2) (β : Fin 2) ↦
      TensorTrain.fttSuffixMat Φ H ((0 : Fin 2).1 + 1) (0 : Fin 2).2 (rightPts β) γ₁
        ⟨0, NeZero.pos (r (Fin.last 2))⟩) = Matrix.of ![![1, 1], ![0, 1]] := by
    ext γ₁ β
    fin_cases γ₁ <;> fin_cases β
    · simp only [Matrix.of_apply]; erw [hR_entry]
      simp only [Fin.sum_univ_two, Φ, H, rightPts]; norm_num
    · simp only [Matrix.of_apply]; erw [hR_entry]
      simp only [Fin.sum_univ_two, Φ, H, rightPts]; norm_num
    · simp only [Matrix.of_apply]; erw [hR_entry]
      simp only [Fin.sum_univ_two, Φ, H, rightPts]; norm_num
    · simp only [Matrix.of_apply]; erw [hR_entry]
      simp only [Fin.sum_univ_two, Φ, H, rightPts]; norm_num
  have hL : IsUnit (Matrix.of (fun α γ₀ ↦
      TensorTrain.fttPrefixMat Φ H (0 : Fin 2).1 (0 : Fin 2).2.le (leftPts α)
        ⟨0, NeZero.pos (r 0)⟩ γ₀)).det := by
    change IsUnit (Matrix.of (fun (α : Fin 1) (γ₀ : Fin 1) ↦
      TensorTrain.fttPrefixMat Φ H (0 : Fin 2).1 (0 : Fin 2).2.le (leftPts α)
        ⟨0, NeZero.pos (r 0)⟩ γ₀)).det
    rw [hL_eq, Matrix.det_one]; exact isUnit_one
  have hΦ : IsUnit (Matrix.of (fun s i ↦ Φ 0 i (midPts s))).det := by
    rw [hΦ_eq, Matrix.det_fin_two]; norm_num
  have hR : IsUnit (Matrix.of (fun γ₁ β ↦
      TensorTrain.fttSuffixMat Φ H ((0 : Fin 2).1 + 1) (0 : Fin 2).2 (rightPts β) γ₁
        ⟨0, NeZero.pos (r (Fin.last 2))⟩)).det := by
    change IsUnit (Matrix.of (fun (γ₁ : Fin 2) (β : Fin 2) ↦
      TensorTrain.fttSuffixMat Φ H ((0 : Fin 2).1 + 1) (0 : Fin 2).2 (rightPts β) γ₁
        ⟨0, NeZero.pos (r (Fin.last 2))⟩)).det
    rw [hR_eq, Matrix.det_fin_two]; norm_num
  refine ⟨Φ, r, hne0, hne2, H, leftPts, midPts, rightPts, rfl, hL, hΦ, hR, ?_⟩
  intro H' hother hmatch
  exact ttCross_core_unique_recovery Φ H H' 0 leftPts midPts rightPts hL hΦ hR hother hmatch

end Section2_3

/-! ### Section 3: Statistical POD, Quadratic-Bilinear ROM, Reduced PMP, Greedy Init & Errata #2 -/

section Section3

open PaperLib

private lemma snapshotCols_snapshotMatrix_eq {N n_t d : ℕ}
    (Y : Fin N → Fin n_t → (Fin d → ℝ)) (col : Fin (N * n_t)) :
    ReducedOrder.snapshotCols (snapshotMatrix Y) col =
      ReducedOrder.snapshotEnsemble N n_t (fun i j ↦ WithLp.toLp 2 (Y i j)) col := by
  ext row
  simp [ReducedOrder.snapshotCols_apply, snapshotMatrix_apply,
    ReducedOrder.snapshotEnsemble_def]

/-- Exact empirical projection residual of `snapshotMatrix Y` onto its leading `l` spatial POD
modes (Sects. 3, eq. `eq:all_snapshots`, L353–366). -/
theorem spod_snapshot_svd_residual {N n_t d l : ℕ}
    (Y : Fin N → Fin n_t → (Fin d → ℝ))
    {σ : Fin (N * n_t) → ℝ} {a : Fin (N * n_t) → Fin (N * n_t) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem
      (ReducedOrder.snapshotCols (snapshotMatrix Y)) σ a)
    (hl : l ≤ N * n_t) :
    ∑ i : Fin N, ∑ j : Fin n_t,
        ‖WithLp.toLp 2 (Y i j) -
          ReducedOrder.podProject
            (fun m : Fin l ↦
              WithLp.toLp 2 (ReducedOrder.svdLeftMode (snapshotMatrix Y) σ a (Fin.castLE hl m)))
            (WithLp.toLp 2 (Y i j))‖ ^ 2 =
      ((N * n_t : ℕ) : ℝ) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (N * n_t) ↦ l ≤ k.val), σ k := by
  let ψ : Fin l → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ WithLp.toLp 2 (ReducedOrder.svdLeftMode (snapshotMatrix Y) σ a (Fin.castLE hl m))
  have hsum :
      ∑ i : Fin N, ∑ j : Fin n_t,
          ‖WithLp.toLp 2 (Y i j) - ReducedOrder.podProject ψ (WithLp.toLp 2 (Y i j))‖ ^ 2 =
        ∑ col : Fin (N * n_t),
          ‖ReducedOrder.snapshotCols (snapshotMatrix Y) col -
            ReducedOrder.podProject ψ (ReducedOrder.snapshotCols (snapshotMatrix Y) col)‖ ^ 2 := by
    rw [← ReducedOrder.sum_snapshotEnsemble N n_t (fun i j ↦ WithLp.toLp 2 (Y i j))
      (fun v ↦ ‖v - ReducedOrder.podProject ψ v‖ ^ 2)]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [snapshotCols_snapshotMatrix_eq]
  rw [hsum]
  simpa only [ReducedOrder.podProject_def] using
    ReducedOrder.sum_norm_sub_podProject_svdLeftMode_sq heig hl

/-- Empirical POD optimality: the leading `l` spatial SVD modes of `snapshotMatrix Y` minimize the
total squared projection error over all orthonormal `l`-frames `ψ` in `EuclideanSpace ℝ (Fin d)`
(Sect. 3, L340–365). -/
theorem spod_snapshot_svd_optimal {N n_t d l : ℕ}
    (Y : Fin N → Fin n_t → (Fin d → ℝ))
    {σ : Fin (N * n_t) → ℝ} {a : Fin (N * n_t) → Fin (N * n_t) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem
      (ReducedOrder.snapshotCols (snapshotMatrix Y)) σ a)
    (hl : l ≤ N * n_t) {ψ : Fin l → EuclideanSpace ℝ (Fin d)} (hψ : Orthonormal ℝ ψ) :
    ∑ i : Fin N, ∑ j : Fin n_t,
        ‖WithLp.toLp 2 (Y i j) -
          ReducedOrder.podProject
            (fun m : Fin l ↦
              WithLp.toLp 2 (ReducedOrder.svdLeftMode (snapshotMatrix Y) σ a (Fin.castLE hl m)))
            (WithLp.toLp 2 (Y i j))‖ ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin n_t,
        ‖WithLp.toLp 2 (Y i j) - ReducedOrder.podProject ψ (WithLp.toLp 2 (Y i j))‖ ^ 2 := by
  let u_svd : Fin l → EuclideanSpace ℝ (Fin d) :=
    fun m ↦ WithLp.toLp 2 (ReducedOrder.svdLeftMode (snapshotMatrix Y) σ a (Fin.castLE hl m))
  have h1 :
      ∑ i : Fin N, ∑ j : Fin n_t,
          ‖WithLp.toLp 2 (Y i j) - ReducedOrder.podProject u_svd (WithLp.toLp 2 (Y i j))‖ ^ 2 =
        ∑ col : Fin (N * n_t),
          ‖ReducedOrder.snapshotCols (snapshotMatrix Y) col -
            ReducedOrder.podProject u_svd
              (ReducedOrder.snapshotCols (snapshotMatrix Y) col)‖ ^ 2 := by
    rw [← ReducedOrder.sum_snapshotEnsemble N n_t (fun i j ↦ WithLp.toLp 2 (Y i j))
      (fun v ↦ ‖v - ReducedOrder.podProject u_svd v‖ ^ 2)]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [snapshotCols_snapshotMatrix_eq]
  have h2 :
      ∑ i : Fin N, ∑ j : Fin n_t,
          ‖WithLp.toLp 2 (Y i j) - ReducedOrder.podProject ψ (WithLp.toLp 2 (Y i j))‖ ^ 2 =
        ∑ col : Fin (N * n_t),
          ‖ReducedOrder.snapshotCols (snapshotMatrix Y) col -
            ReducedOrder.podProject ψ (ReducedOrder.snapshotCols (snapshotMatrix Y) col)‖ ^ 2 := by
    rw [← ReducedOrder.sum_snapshotEnsemble N n_t (fun i j ↦ WithLp.toLp 2 (Y i j))
      (fun v ↦ ‖v - ReducedOrder.podProject ψ v‖ ^ 2)]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [snapshotCols_snapshotMatrix_eq]
  rw [h1, h2]
  exact ReducedOrder.sum_norm_sub_podProject_svdLeftMode_sq_le heig hl hψ

/-- Galerkin projection of a quadratic-bilinear control system `S` onto `U_l` coincides with the
pre-reduced quadratic-bilinear system `S.reduce U_l` (Remark 3.2, eq. `red_quad_bil`, L408–417). -/
theorem quadBilinear_reduced_eq_reducedRhs {d l m : ℕ} {P : Type*}
    (U_l : Matrix (Fin d) (Fin l) ℝ) (S : QuadBilinearSystem d m P)
    (y_l : Fin l → ℝ) (u : Fin m → ℝ) (μ : P) :
    reducedRhs U_l S.eval y_l u μ = (S.reduce U_l).eval y_l u μ := by
  rw [reducedRhs_apply, QuadBilinearSystem.eval_def, QuadBilinearSystem.eval_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
    QuadBilinearSystem.reduce_A, QuadBilinearSystem.reduce_T, QuadBilinearSystem.reduce_N,
    QuadBilinearSystem.reduce_B, QuadBilinearSystem.reduce_theta, QuadBilinearSystem.reduce_theta0]
  have hkron : (U_l ⊗ₖ U_l) *ᵥ kronSelf y_l = kronSelf (U_l *ᵥ y_l) := by
    simp_rw [kronSelf_def]
    exact Matrix.kronecker_mulVec_mul U_l U_l y_l y_l
  simp only [← Matrix.mulVec_mulVec, hkron]

/-- Adjoint chain rule for the Galerkin-reduced PMP system (eq. `pmp_red`, L432): differentiates
`y_l ↦ reducedRhs U_l f y_l u μ` and `z_l ↦ L (U_l *ᵥ z_l.ofLp) u`, and identifies the reduced
adjoint pullback `(D f_l)ᵀ p_l + ∇_{y_l} L = U_lᵀ (Dfᵀ (U_l p_l) + ∇_y L)`. -/
theorem reduced_pmp_adjoint_chain_rule {d l m : ℕ} {P : Type*}
    (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ))
    (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (y_l p_l : Fin l → ℝ) (u : Fin m → ℝ) (μ : P)
    {Df : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {gradL : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt (fun y ↦ f y u μ) Df (U_l *ᵥ y_l))
    (hL : HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ L z.ofLp u)
      gradL (WithLp.toLp 2 (U_l *ᵥ y_l))) :
    let Df_l : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ) :=
      U_lᵀ.mulVecLin.toContinuousLinearMap.comp (Df.comp U_l.mulVecLin.toContinuousLinearMap)
    HasFDerivAt (fun z_l ↦ reducedRhs U_l f z_l u μ) Df_l y_l ∧
    HasGradientAt (fun z_l : EuclideanSpace ℝ (Fin l) ↦ L (U_l *ᵥ z_l.ofLp) u)
      (WithLp.toLp 2 (U_lᵀ *ᵥ gradL.ofLp)) (WithLp.toLp 2 y_l) ∧
    (LinearMap.toMatrix' Df_l.toLinearMap)ᵀ *ᵥ p_l =
      U_lᵀ *ᵥ ((LinearMap.toMatrix' Df.toLinearMap)ᵀ *ᵥ (U_l *ᵥ p_l)) ∧
    (LinearMap.toMatrix' Df_l.toLinearMap)ᵀ *ᵥ p_l + U_lᵀ *ᵥ gradL.ofLp =
      U_lᵀ *ᵥ ((LinearMap.toMatrix' Df.toLinearMap)ᵀ *ᵥ (U_l *ᵥ p_l) + gradL.ofLp) := by
  dsimp only
  let A_lin : (Fin l → ℝ) →L[ℝ] (Fin d → ℝ) := U_l.mulVecLin.toContinuousLinearMap
  let B_lin : (Fin d → ℝ) →L[ℝ] (Fin l → ℝ) := U_lᵀ.mulVecLin.toContinuousLinearMap
  let Df_l : (Fin l → ℝ) →L[ℝ] (Fin l → ℝ) := B_lin.comp (Df.comp A_lin)
  have hf_red : HasFDerivAt (fun z_l ↦ reducedRhs U_l f z_l u μ) Df_l y_l := by
    have h1 : HasFDerivAt (fun z_l ↦ f (A_lin z_l) u μ) (Df.comp A_lin) y_l :=
      hf.comp y_l A_lin.hasFDerivAt
    have h2 : HasFDerivAt (fun z_l ↦ B_lin (f (A_lin z_l) u μ))
        (B_lin.comp (Df.comp A_lin)) y_l :=
      B_lin.hasFDerivAt.comp y_l h1
    simpa only [reducedRhs_def, B_lin, A_lin, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply] using h2
  have hL_red : HasGradientAt (fun z_l : EuclideanSpace ℝ (Fin l) ↦ L (U_l *ᵥ z_l.ofLp) u)
      (WithLp.toLp 2 (U_lᵀ *ᵥ gradL.ofLp)) (WithLp.toLp 2 y_l) := by
    let U_E : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((toLpCLM d).comp A_lin).comp (ofLpCLM l)
    have hU_E_apply : ∀ z_l : EuclideanSpace ℝ (Fin l), U_E z_l = WithLp.toLp 2 (U_l *ᵥ z_l.ofLp) :=
      fun _ ↦ rfl
    have hcomp_fderiv :
        HasFDerivAt (fun z_l : EuclideanSpace ℝ (Fin l) ↦ L (U_l *ᵥ z_l.ofLp) u)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) gradL).comp U_E)
          (WithLp.toLp 2 y_l) := by
      have hL_fderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ L z.ofLp u)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) gradL)
          (WithLp.toLp 2 (U_l *ᵥ y_l)) := hL.hasFDerivAt
      simpa only [Function.comp_def, hU_E_apply] using
        hL_fderiv.comp (WithLp.toLp 2 y_l) U_E.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp_fderiv.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hU_E_apply]
    have hgradL_eq : gradL = WithLp.toLp 2 gradL.ofLp := rfl
    have hv_eq : v = WithLp.toLp 2 v.ofLp := rfl
    rw [hgradL_eq, inner_toLp_eq_dotProduct]
    conv_rhs => rw [hv_eq]
    rw [inner_toLp_eq_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hmat_pullback :
      (LinearMap.toMatrix' Df_l.toLinearMap)ᵀ *ᵥ p_l =
        U_lᵀ *ᵥ ((LinearMap.toMatrix' Df.toLinearMap)ᵀ *ᵥ (U_l *ᵥ p_l)) := by
    have htoMat : LinearMap.toMatrix' Df_l.toLinearMap =
        U_lᵀ * LinearMap.toMatrix' Df.toLinearMap * U_l := by
      change LinearMap.toMatrix' (B_lin.toLinearMap ∘ₗ (Df.toLinearMap ∘ₗ A_lin.toLinearMap)) = _
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp]
      have hA : LinearMap.toMatrix' A_lin.toLinearMap = U_l := by
        ext i j; simp [A_lin]
      have hB : LinearMap.toMatrix' B_lin.toLinearMap = U_lᵀ := by
        ext i j; simp [B_lin]
      rw [hA, hB, Matrix.mul_assoc]
    rw [htoMat, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨hf_red, hL_red, hmat_pullback, ?_⟩
  rw [hmat_pullback, Matrix.mulVec_add]

/-- Algorithm 2 greedy initial guess achieves cost no higher than `u0` (eq. `guess`, L467). -/
theorem greedyInitialGuess_le_left {U : Type*} (J : U → ℝ) (u0 uRed : U) :
    J (greedyInitialGuess J u0 uRed) ≤ J u0 := by
  rw [greedyInitialGuess_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Algorithm 2 greedy initial guess achieves cost no higher than `uRed` (eq. `guess`, L467). -/
theorem greedyInitialGuess_le_right {U : Type*} (J : U → ℝ) (u0 uRed : U) :
    J (greedyInitialGuess J u0 uRed) ≤ J uRed := by
  rw [greedyInitialGuess_def]
  split_ifs with h
  · exact le_rfl
  · exact (not_le.mp h).le

/-- Algorithm 2 greedy initial guess belongs to `{u0, uRed}` (eq. `guess`, L467). -/
theorem greedyInitialGuess_mem {U : Type*} (J : U → ℝ) (u0 uRed : U) :
    greedyInitialGuess J u0 uRed ∈ ({u0, uRed} : Set U) := by
  rw [greedyInitialGuess_def]
  split_ifs <;> simp

/-- Monotonicity of the captured POD energy ratio `spodEnergyRatio σ` (eq. `err_ind`, L360). -/
theorem spodEnergyRatio_mono {M : ℕ} (σ : Fin M → ℝ) :
    Monotone (spodEnergyRatio σ) := by
  intro a b hab
  rw [spodEnergyRatio_def, spodEnergyRatio_def]
  exact ReducedOrder.podEnergyRatio_mono (fun j ↦ sq_nonneg (σ j)) hab

/-- **Constructive disproof of literal `err_ind` / `alg_1` stopping criterion (Eq. 20,
L360, L395)**: for genuine positive antitone singular values `σ = ![2, 1]` and threshold
`ε = 1 / 2` (`0 < ε < 1`), `spodEnergyRatio σ 0 = 0 < ε ^ 2` holds while
`spodEnergyRatio σ 1 = 4 / 5 ≥ ε ^ 2` and `spodEnergyRatio σ 2 = 1 ≥ ε ^ 2`, so literal
`min ℓ : ℰ_{μ_}(ℓ) < ε^2` selects `ℓ = 0`. -/
theorem errata_pod_energy_indicator_disproof :
    let σ : Fin 2 → ℝ := ![2, 1]
    let ε : ℝ := 1 / 2
    Antitone σ ∧ (∀ j, 0 < σ j) ∧ 0 < ε ∧ ε < 1 ∧
      spodEnergyRatio σ 0 < ε ^ 2 ∧
      ¬ (spodEnergyRatio σ 1 < ε ^ 2) ∧
      ¬ (spodEnergyRatio σ 2 < ε ^ 2) ∧
      IsLeast {l : ℕ | spodEnergyRatio σ l < ε ^ 2} 0 := by
  dsimp only
  let σ : Fin 2 → ℝ := ![2, 1]
  let ε : ℝ := 1 / 2
  have hanti : Antitone σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hpos : ∀ j, 0 < σ j := fun j ↦ by fin_cases j <;> norm_num [σ]
  have hr0 : spodEnergyRatio σ 0 = 0 := by
    rw [spodEnergyRatio_def, ReducedOrder.podEnergyRatio_zero]
  have hr1 : spodEnergyRatio σ 1 = 4 / 5 := by
    rw [spodEnergyRatio_eq]
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 1) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, Fin.sum_univ_two]
    norm_num [σ]
  have hr2 : spodEnergyRatio σ 2 = 1 := by
    rw [spodEnergyRatio_def, ReducedOrder.podEnergyRatio_of_ge]
    · simp [ReducedOrder.podTotalEnergy_def, Fin.sum_univ_two, σ]
      norm_num
    · exact le_rfl
  refine ⟨hanti, hpos, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hr0]; norm_num [ε]
  · rw [hr1]; norm_num [ε]
  · rw [hr2]; norm_num [ε]
  · refine ⟨?_, fun l _ ↦ Nat.zero_le l⟩
    rw [Set.mem_ofPred_eq, hr0]; norm_num [ε]

/-- **Sharp repair of Errata #2**: the residual energy ratio `spodResidualRatio σ` is antitone
(monotone nonincreasing) in the retained rank `l`. -/
theorem spodResidualRatio_anti {M : ℕ} (σ : Fin M → ℝ) :
    Antitone (spodResidualRatio σ) := fun _ _ hle ↦ by
  rw [spodResidualRatio_def, spodResidualRatio_def]
  exact sub_le_sub_left (spodEnergyRatio_mono σ hle) 1

/-- When total energy `0 < ∑ j, σ j ^ 2`, `spodResidualRatio σ l` equals the relative discarded
tail energy `(∑ j with l ≤ j.1, σ j ^ 2) / (∑ j, σ j ^ 2)` (repairing eq. `err_ind`, L360). -/
theorem spodResidualRatio_eq_tail_div {M : ℕ} {σ : Fin M → ℝ} (hpos : 0 < ∑ j : Fin M, σ j ^ 2)
    (l : ℕ) :
    spodResidualRatio σ l =
      (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ l ≤ j.1), σ j ^ 2) /
        (∑ j : Fin M, σ j ^ 2) := by
  rw [spodResidualRatio_def, spodEnergyRatio_def,
    ReducedOrder.podEnergyRatio_eq_one_sub (by simpa [ReducedOrder.podTotalEnergy_def] using hpos),
    sub_sub_cancel, ReducedOrder.podResidualEnergy_def, ReducedOrder.podTotalEnergy_def]

/-- Saturation and exact minimal-rank selection for the repaired indicator `spodResidualRatio`:
for `0 < ∑ j, σ j ^ 2` and `0 < ε`, `spodResidualRatio σ M = 0 < ε ^ 2`, so the set
`{l | spodResidualRatio σ l < ε ^ 2}` has a least element `l_min ≤ M` achieving discarded energy
ratio `< ε ^ 2` with minimality (repairing Alg. 1 line `err_ind`, L395). -/
theorem spodResidualRatio_min_rank_repair {M : ℕ} {σ : Fin M → ℝ}
    (hpos : 0 < ∑ j : Fin M, σ j ^ 2) {ε : ℝ} (hε : 0 < ε) :
    spodResidualRatio σ M = 0 ∧
      spodResidualRatio σ M < ε ^ 2 ∧
      ∃ l_min : ℕ, l_min ≤ M ∧
        IsLeast {l : ℕ | spodResidualRatio σ l < ε ^ 2} l_min ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ l_min ≤ j.1), σ j ^ 2) /
            (∑ j : Fin M, σ j ^ 2) < ε ^ 2 := by
  classical
  have hM0 : spodResidualRatio σ M = 0 := by
    rw [spodResidualRatio_eq_tail_div hpos M,
      show Finset.univ.filter (fun j : Fin M ↦ M ≤ j.1) = ∅ from by
        ext j; simp [not_le.mpr j.isLt],
      Finset.sum_empty, zero_div]
  have hMlt : spodResidualRatio σ M < ε ^ 2 := by rw [hM0]; positivity
  let S : Set ℕ := {l : ℕ | spodResidualRatio σ l < ε ^ 2}
  have hne : ∃ l, l ∈ S := ⟨M, hMlt⟩
  let l_min := Nat.find hne
  have hl_mem : l_min ∈ S := Nat.find_spec hne
  have hl_min : IsLeast S l_min := ⟨hl_mem, fun l hl ↦ Nat.find_min' hne hl⟩
  have hl_le : l_min ≤ M := Nat.find_min' hne hMlt
  refine ⟨hM0, hMlt, l_min, hl_le, hl_min, ?_⟩
  rwa [← spodResidualRatio_eq_tail_div hpos l_min]

end Section3

end Papers.arxiv_2311_16332
