module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Bhandari, Jakiw Pidstrigach,
   Sebastian Reich, "Affine Invariant ensemble transform methods to improve predictive uncertainty
   in neural networks", arXiv:2309.04742 (v1, 2023-09-09), https://arxiv.org/abs/2309.04742.
   Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2309_04742.MeanFieldExistence
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import PaperLib.Analysis.ODE.NonautonomousFlow
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Continuity-Equation Propagation & Kernel-Invariance Helpers

Technical machinery supporting weak continuity-equation uniqueness (`Proposition 2` and
`Proposition 4`, Equation (22), `equ:second_order_mf_pde`):

- Affine decomposition `driftLinOf` / `driftShiftOf` of `aldiDrift` and uniform linear-growth
  bounds from uniform second-moment bounds;
- Rational quartic Lyapunov cutoff argument (`uniform_quartic_moment_of_isContinuityEquation`)
  upgrading uniform second-moment bounds along a continuity-equation curve to uniform
  fourth-moment bounds;
- Continuous dependence of `driftLinOf (ν_s)` and `driftShiftOf (ν_s)` along narrowly continuous
  curves (`continuousOn_driftLinOf_and_driftShiftOf`);
- Clamped fundamental matrix / affine propagator preserving Gaussianity along arbitrary weak
  continuity-equation solutions (`clampedPropagator_eq_gaussian`);
- Fixed-kernel invariance `ker (M_s P₀ M_sᵀ) = ker P₀` via linear homogeneous ODE uniqueness
  (`ker_conj_eq_of_inv_linear_ode`).
-/

public section
noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_04742

section ContinuityPDEHelpers

variable {D N : ℕ} (Φ : Matrix (Fin D) (Fin N) ℝ) (d : EuclideanSpace ℝ (Fin N))
  (m_prior : EuclideanSpace ℝ (Fin D))

private lemma toEuclideanLin_mul_aux {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (u : Finset ι)
    {f : ι → X → ℝ} {s : Set X} (hf : ∀ i ∈ u, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a u ha ih =>
    refine ((hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

private lemma continuous_toEuclideanLin_apply_aux {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin D) (Fin D) ℝ} {v : X → EuclideanSpace ℝ (Fin D)}
    (hA : Continuous A) (hv : Continuous v) : Continuous (fun x ↦ (A x).toEuclideanLin (v x)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.continuous.comp <|
    continuous_pi fun i ↦ continuous_finset_sum_aux Finset.univ fun j _ ↦
      ((continuous_id.matrix_elem i j).comp hA).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hv)

open scoped Matrix.Norms.Frobenius in
private lemma hasDerivAt_matrix_iff_aux {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔
      ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun t ↦ A t i j) (A' i j) s := by
  let e : (Fin m → Fin n → ℝ) ≃L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    { toFun := Matrix.of, invFun := fun M i j ↦ M i j, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_id.matrixOf,
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_id.matrix_elem i j }
  constructor
  · intro h i j
    have h' : HasDerivAt (fun t ↦ e.symm (A t)) (e.symm A') s :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h' i) j
  · intro h
    have h' : HasDerivAt (fun t ↦ e (fun i j ↦ A t i j)) (e (fun i j ↦ A' i j)) s :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j)
    exact h'

open scoped Matrix.Norms.Frobenius in
private lemma hasDerivAt_matrix_mul_aux {m n k : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin k) ℝ} {B' : Matrix (Fin n) (Fin k) ℝ}
    {s : ℝ} (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B s + A s * B') s := by
  rw [hasDerivAt_matrix_iff_aux] at hA hB ⊢; intro i j
  have hsum : HasDerivAt (fun t ↦ ∑ r : Fin n, A t i r * B t r j)
      (∑ r : Fin n, (A' i r * B s r j + A s i r * B' r j)) s :=
    HasDerivAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)
  simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hsum

/-- Linear drift matrix `1/2 I - 1/2 P_μ (Φ R_μ Φᵀ + P_prior⁻¹)` of `aldiDrift`. -/
def driftLinOf (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) : Matrix (Fin D) (Fin D) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) -
    (1 / 2 : ℝ) • (TauCeti.covMatrix μ *
      (Φ * measureExpMat μ (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹))

/-- Definitional unfolding of `driftLinOf`. -/
theorem driftLinOf_def (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    driftLinOf Φ P_prior μ = (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) -
      (1 / 2 : ℝ) • (TauCeti.covMatrix μ *
        (Φ * measureExpMat μ (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹)) := by
  unfold driftLinOf; rfl

/-- Affine shift term `aldiDrift μ 0`. -/
def driftShiftOf (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) : EuclideanSpace ℝ (Fin D) :=
  aldiDrift Φ d m_prior P_prior μ 0

/-- Definitional unfolding of `driftShiftOf`. -/
theorem driftShiftOf_def (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) :
    driftShiftOf Φ d m_prior P_prior μ = aldiDrift Φ d m_prior P_prior μ 0 := by
  unfold driftShiftOf; rfl

theorem aldiDrift_eq_driftLinOf_add_driftShiftOf (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin D))) (x : EuclideanSpace ℝ (Fin D)) :
    aldiDrift Φ d m_prior P_prior μ x =
      (driftLinOf Φ P_prior μ).toEuclideanLin x + driftShiftOf Φ d m_prior P_prior μ := by
  rw [aldiDrift_def, driftLinOf, driftShiftOf, aldiDrift_def]
  simp only [measureCov_def, measureMean_def, map_sub, map_add, map_smul, map_zero,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, toEuclideanLin_mul_aux, LinearMap.comp_apply]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    zero_sub, WithLp.ofLp_zero, Pi.zero_apply]
  ring

theorem driftLinOf_multivariateGaussian (P_prior : Matrix (Fin D) (Fin D) ℝ)
    (m : EuclideanSpace ℝ (Fin D)) {P : Matrix (Fin D) (Fin D) ℝ} (hP : P.PosSemidef) :
    driftLinOf Φ P_prior (multivariateGaussian m P) = meanFieldLinGen Φ P_prior m P := by
  rw [driftLinOf, meanFieldLinGen_def, TauCeti.Probability.covMatrix_multivariateGaussian m hP]

theorem uniform_drift_bounds_of_integral_sq_le (P_prior : Matrix (Fin D) (Fin D) ℝ)
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))} {T M : ℝ}
    (hprob : ∀ s ∈ Set.Icc 0 T, (ν s : Measure (EuclideanSpace ℝ (Fin D))) Set.univ = 1)
    (hm2 : ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, ‖x‖ ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ M) :
    ∃ K_v : ℝ, 0 ≤ K_v ∧
      (∀ s ∈ Set.Icc 0 T,
        matOpNorm (driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))) ≤ K_v ∧
        ‖driftShiftOf Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ ≤ K_v) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin D),
        ‖aldiDrift Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D))) x‖ ≤
          K_v * (1 + ‖x‖)) := by
  let M' := max M 0
  let B_cov := M'; let B_m := 1 + M'; let B_y := Real.sqrt N + ‖d‖
  let B_mat := matOpNorm Φ ^ 2 * (1 / 4 : ℝ) + matOpNorm P_prior⁻¹
  let KL_bd : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * (B_cov * B_mat)
  let Kc_bd : ℝ := (1 / 2 : ℝ) * B_cov * (matOpNorm Φ *
    ((1 / 4 : ℝ) * matOpNorm Φ * B_m + 2 * B_y) + matOpNorm P_prior⁻¹ * (B_m + 2 * ‖m_prior‖)) +
    (1 / 2 : ℝ) * B_m
  let K_v := max (max KL_bd Kc_bd) 0
  have h_bd : ∀ s ∈ Set.Icc 0 T,
      matOpNorm (driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))) ≤ K_v ∧
      ‖driftShiftOf Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ ≤ K_v := by
    intro s hs
    have : IsProbabilityMeasure (ν s : Measure (EuclideanSpace ℝ (Fin D))) := ⟨hprob s hs⟩
    have hint2 := (hm2 s hs).1
    have hsq_le : ∫ x, ‖x‖ ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ M' :=
      (hm2 s hs).2.trans (le_max_left M 0)
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
      ((integrable_const (1 : ℝ)).add hint2).mono' continuous_norm.aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg x), Pi.add_apply]; nlinarith [sq_nonneg (‖x‖ - 1)])
    have hm_norm : ‖measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ ≤ B_m := by
      rw [measureMean_def]
      calc ‖∫ x, x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))‖
        _ ≤ ∫ x, ‖x‖ ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) := norm_integral_le_integral_norm _
        _ ≤ ∫ x, (1 + ‖x‖ ^ 2) ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
            integral_mono hint1 ((integrable_const 1).add hint2) fun x ↦ by
              nlinarith [sq_nonneg (‖x‖ - 1)]
        _ = 1 + ∫ x, ‖x‖ ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) := by
            rw [integral_add (integrable_const 1) hint2, integral_const, probReal_univ, one_smul]
        _ ≤ B_m := add_le_add_right hsq_le 1
    have hmem2 : MemLp (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) 2
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
      (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr hint2
    have hcov_psd : (TauCeti.covMatrix (ν s : Measure (EuclideanSpace ℝ (Fin D)))).PosSemidef :=
      TauCeti.posSemidef_covMatrix _ hmem2
    have hcov_tr : (TauCeti.covMatrix (ν s : Measure (EuclideanSpace ℝ (Fin D)))).trace ≤
        B_cov := by
      have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) hmem2 0
      simp only [sub_zero] at h2
      have hn : 0 ≤ ‖∫ x, x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ ^ 2 := sq_nonneg _
      linarith
    have hcov_op : matOpNorm (TauCeti.covMatrix (ν s : Measure (EuclideanSpace ℝ (Fin D)))) ≤
        B_cov :=
      (matOpNorm_le_matFrobNorm _).trans
        ((matFrobNorm_le_trace_of_posSemidef hcov_psd).trans hcov_tr)
    have hR_op : matOpNorm (measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
        (logisticWeightMat Φ)) ≤ 1 / 4 := matOpNorm_measureExpMat_logisticWeightMat_le Φ _
    have hy_bd : ‖measureExp (ν s : Measure (EuclideanSpace ℝ (Fin D))) (logisticProb Φ) - d‖ ≤
        B_y := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [measureExp_def]
      refine (norm_integral_le_of_norm_le_const (C := Real.sqrt N) (.of_forall fun x ↦ ?_)).trans_eq
        (by simp [probReal_univ])
      calc ‖logisticProb Φ x‖
        _ = Real.sqrt (∑ n : Fin N, ‖logisticProb Φ x n‖ ^ 2) := EuclideanSpace.norm_eq _
        _ ≤ Real.sqrt (∑ _n : Fin N, (1 : ℝ)) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun n _ ↦ ?_)
            rw [Real.norm_eq_abs, sq_abs, logisticProb_apply]
            have hsig0 := (Real.sigmoid_pos ⟪x, featureCol Φ n⟫).le
            have hsig1 := (Real.sigmoid_lt_one ⟪x, featureCol Φ n⟫).le
            nlinarith
        _ = Real.sqrt N := by simp
    have hM_op : matOpNorm (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
        (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹) ≤ B_mat := by
      refine (matOpNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
      calc matOpNorm (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
            (logisticWeightMat Φ) * Φᵀ)
        _ ≤ matOpNorm (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
              (logisticWeightMat Φ)) * matOpNorm Φᵀ := matOpNorm_mul_le _ _
        _ ≤ (matOpNorm Φ * matOpNorm (measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
              (logisticWeightMat Φ))) * matOpNorm Φᵀ :=
            mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _)
        _ = matOpNorm Φ ^ 2 * matOpNorm (measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
              (logisticWeightMat Φ)) := by rw [matOpNorm_transpose]; ring
        _ ≤ matOpNorm Φ ^ 2 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hR_op (sq_nonneg _)
    have hKL : matOpNorm (driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))) ≤
        KL_bd := by
      have h1_le : matOpNorm (1 : Matrix (Fin D) (Fin D) ℝ) ≤ 1 := by
        rw [matOpNorm_eq_opNorm_toContinuousLinearMap, Matrix.toLpLin_one]
        exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin D))
      calc matOpNorm (driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D))))
        _ ≤ matOpNorm ((1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) +
            matOpNorm ((1 / 2 : ℝ) • (TauCeti.covMatrix (ν s : Measure (EuclideanSpace ℝ (Fin D)))
              * (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
                  (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹))) := matOpNorm_sub_le _ _
        _ = (1 / 2 : ℝ) * matOpNorm (1 : Matrix (Fin D) (Fin D) ℝ) +
            (1 / 2 : ℝ) * matOpNorm (TauCeti.covMatrix (ν s : Measure (EuclideanSpace ℝ (Fin D)))
              * (Φ * measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
                  (logisticWeightMat Φ) * Φᵀ + P_prior⁻¹)) := by
            rw [matOpNorm_smul, matOpNorm_smul, abs_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (B_cov * B_mat) := by
            gcongr; exact (matOpNorm_mul_le _ _).trans (mul_le_mul hcov_op hM_op
              (matOpNorm_nonneg _) (by positivity))
        _ = KL_bd := by ring
    have hKc : ‖driftShiftOf Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ ≤
        Kc_bd := by
      rw [driftShiftOf, aldiDrift_def]
      set m_s := measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D)))
      set P_s := measureCov (ν s : Measure (EuclideanSpace ℝ (Fin D)))
      set R_s := measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D))) (logisticWeightMat Φ)
      set y_s := measureExp (ν s : Measure (EuclideanSpace ℝ (Fin D))) (logisticProb Φ)
      have hP_s : matOpNorm P_s ≤ B_cov := by dsimp only [P_s]; rw [measureCov_def]; exact hcov_op
      have hterm1 : ‖Φ.toEuclideanLin (R_s.toEuclideanLin (Φᵀ.toEuclideanLin (0 - m_s)) +
          (2 : ℝ) • (y_s - d))‖ ≤ matOpNorm Φ * ((1 / 4 : ℝ) * matOpNorm Φ * B_m + 2 * B_y) := by
        refine (norm_toEuclideanLin_le _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (matOpNorm_nonneg _))
        · have hΦ_nn := matOpNorm_nonneg Φ
          calc ‖R_s.toEuclideanLin (Φᵀ.toEuclideanLin (0 - m_s))‖
            _ ≤ matOpNorm R_s * ‖Φᵀ.toEuclideanLin (0 - m_s)‖ := norm_toEuclideanLin_le _ _
            _ ≤ (1 / 4 : ℝ) * (matOpNorm Φᵀ * ‖0 - m_s‖) :=
                mul_le_mul hR_op (norm_toEuclideanLin_le _ _) (norm_nonneg _) (by norm_num)
            _ = (1 / 4 : ℝ) * (matOpNorm Φ * ‖m_s‖) := by
                rw [matOpNorm_transpose, zero_sub, norm_neg]
            _ ≤ (1 / 4 : ℝ) * (matOpNorm Φ * B_m) := by gcongr
            _ = (1 / 4 : ℝ) * matOpNorm Φ * B_m := by ring
        · rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          exact mul_le_mul_of_nonneg_left hy_bd zero_le_two
      have hterm2 : ‖P_prior⁻¹.toEuclideanLin (0 + m_s - (2 : ℝ) • m_prior)‖ ≤
          matOpNorm P_prior⁻¹ * (B_m + 2 * ‖m_prior‖) := by
        refine (norm_toEuclideanLin_le _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (matOpNorm_nonneg _))
        rw [zero_add]
        refine (norm_sub_le _ _).trans (add_le_add hm_norm ?_)
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      calc ‖-(1 / 2 : ℝ) • P_s.toEuclideanLin (Φ.toEuclideanLin (R_s.toEuclideanLin
              (Φᵀ.toEuclideanLin (0 - m_s)) + (2 : ℝ) • (y_s - d)) +
              P_prior⁻¹.toEuclideanLin (0 + m_s - (2 : ℝ) • m_prior)) + (1 / 2 : ℝ) • (0 - m_s)‖
        _ ≤ ‖-(1 / 2 : ℝ) • P_s.toEuclideanLin (Φ.toEuclideanLin (R_s.toEuclideanLin
              (Φᵀ.toEuclideanLin (0 - m_s)) + (2 : ℝ) • (y_s - d)) +
              P_prior⁻¹.toEuclideanLin (0 + m_s - (2 : ℝ) • m_prior))‖ +
            ‖(1 / 2 : ℝ) • (0 - m_s)‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (matOpNorm P_s * (‖Φ.toEuclideanLin (R_s.toEuclideanLin
              (Φᵀ.toEuclideanLin (0 - m_s)) + (2 : ℝ) • (y_s - d))‖ +
              ‖P_prior⁻¹.toEuclideanLin (0 + m_s - (2 : ℝ) • m_prior)‖)) + (1 / 2 : ℝ) * ‖m_s‖ := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), norm_smul,
              Real.norm_of_nonneg (by norm_num), zero_sub, norm_neg]
            exact add_le_add (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le _ _).trans
              (mul_le_mul_of_nonneg_left (norm_add_le _ _) (matOpNorm_nonneg _))) (by norm_num))
              le_rfl
        _ ≤ (1 / 2 : ℝ) * B_cov * (matOpNorm Φ *
              ((1 / 4 : ℝ) * matOpNorm Φ * B_m + 2 * B_y) +
              matOpNorm P_prior⁻¹ * (B_m + 2 * ‖m_prior‖)) + (1 / 2 : ℝ) * B_m := by
            rw [← mul_assoc]
            refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hP_s (by norm_num))
              (add_le_add hterm1 hterm2) (add_nonneg (norm_nonneg _) (norm_nonneg _))
              (by positivity)) (mul_le_mul_of_nonneg_left hm_norm (by norm_num))
        _ = Kc_bd := rfl
    exact ⟨hKL.trans ((le_max_left _ _).trans (le_max_left _ _)),
      hKc.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  refine ⟨K_v, le_max_right _ _, h_bd, fun s hs x ↦ ?_⟩
  rw [aldiDrift_eq_driftLinOf_add_driftShiftOf]
  have h1 := (h_bd s hs).1; have h2 := (h_bd s hs).2
  calc ‖(driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))).toEuclideanLin x +
        driftShiftOf Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))‖
    _ ≤ ‖(driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))).toEuclideanLin x‖ +
        ‖driftShiftOf Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ :=
        norm_add_le _ _
    _ ≤ K_v * ‖x‖ + K_v :=
        add_le_add ((norm_toEuclideanLin_le _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))) h2
    _ = K_v * (1 + ‖x‖) := by ring

private def cutoffQuartic {D : ℕ} (R : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ((1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ))) ^ 2

private lemma cutoffQuartic_nonneg {D : ℕ} (R : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ cutoffQuartic R x := sq_nonneg _

private lemma cutoffQuartic_le {D : ℕ} {R : ℕ} (hR : 1 ≤ R) (x : EuclideanSpace ℝ (Fin D)) :
    cutoffQuartic R x ≤ (R : ℝ) ^ 2 := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hden : 0 < 1 + ‖x‖ ^ 2 / (R : ℝ) := by positivity
  have hnum : (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ≤ (R : ℝ) := by
    rw [div_le_iff₀ hden]
    calc 1 + ‖x‖ ^ 2 = 1 + (R : ℝ) * (‖x‖ ^ 2 / (R : ℝ)) := by field_simp
      _ ≤ (R : ℝ) + (R : ℝ) * (‖x‖ ^ 2 / (R : ℝ)) := by gcongr
      _ = (R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ)) := by ring
  exact pow_le_pow_left₀ (div_nonneg (by positivity) hden.le) hnum 2

private lemma cutoffQuartic_le_one_add_sq_sq {D : ℕ} (R : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    cutoffQuartic R x ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
  have hden : 1 ≤ 1 + ‖x‖ ^ 2 / (R : ℝ) := le_add_of_nonneg_right (by positivity)
  exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hden) 2

private lemma contDiff_cutoffQuartic {D : ℕ} {R : ℕ} (hR : 1 ≤ R) :
    ContDiff ℝ 1 (cutoffQuartic (D := D) R) := by
  have hRr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hnsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin D) ↦ ‖x‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hdiv : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin D) ↦
      (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ))) :=
    (contDiff_const.add hnsq).div (contDiff_const.add (hnsq.div_const (R : ℝ)))
      fun x ↦ ne_of_gt (by positivity)
  exact hdiv.pow 2

private lemma hasFDerivAt_cutoffQuartic {D : ℕ} {R : ℕ} (hR : 1 ≤ R)
    (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (cutoffQuartic R)
      ((4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) /
        (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3) • innerSL ℝ x) x := by
  have hRr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hd_ne : 1 + ‖x‖ ^ 2 / (R : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x :=
    ((hasFDerivAt_id x).norm_sq).congr_fderiv (by ext w; simp [two_smul])
  let g1d : ℝ → ℝ := ((fun u ↦ 1 + u) / fun u ↦ 1 + u / (R : ℝ)) ^ 2
  have hg1d : HasDerivAt g1d (2 * ((1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ))) *
      ((1 * (1 + ‖x‖ ^ 2 / (R : ℝ)) - (1 + ‖x‖ ^ 2) * (1 / (R : ℝ))) /
        (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 2)) (‖x‖ ^ 2) := by
    have hu : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 (‖x‖ ^ 2) := (hasDerivAt_id _).const_add 1
    have hd : HasDerivAt (fun u : ℝ ↦ 1 + u / (R : ℝ)) (1 / (R : ℝ)) (‖x‖ ^ 2) := by
      simpa using ((hasDerivAt_id (‖x‖ ^ 2)).div_const (R : ℝ)).const_add 1
    exact ((hu.div hd hd_ne).pow 2).congr_deriv (by simp)
  refine (hg1d.comp_hasFDerivAt x hnsq).congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hd_ne, hRr.ne']
  ring

private lemma fderiv_cutoffQuartic_norm_le {D : ℕ} {R : ℕ} (hR : 1 ≤ R)
    (x : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (cutoffQuartic R) x‖ ≤ 4 * (R : ℝ) ^ 2 := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  rw [(hasFDerivAt_cutoffQuartic hR x).fderiv, norm_smul]
  have hd_pos : 0 < 1 + ‖x‖ ^ 2 / (R : ℝ) := by positivity
  have hc1 : 0 ≤ 1 - 1 / (R : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hRr (by positivity))
  have hc2 : 1 - 1 / (R : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hnum1 : 1 + ‖x‖ ^ 2 ≤ (R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ)) := by
    calc 1 + ‖x‖ ^ 2 = 1 + (R : ℝ) * (‖x‖ ^ 2 / (R : ℝ)) := by field_simp
      _ ≤ (R : ℝ) + (R : ℝ) * (‖x‖ ^ 2 / (R : ℝ)) := by gcongr
      _ = (R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ)) := by ring
  have hx_le : ‖x‖ ≤ (R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ)) :=
    (show ‖x‖ ≤ 1 + ‖x‖ ^ 2 by nlinarith [sq_nonneg (‖x‖ - 1)]).trans hnum1
  have hin : ‖innerSL ℝ x‖ ≤ (R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ)) :=
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun w ↦ by
      rw [innerSL_apply_apply]; exact norm_inner_le_norm x w).trans hx_le
  have hcoeff : ‖4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3‖ =
      4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3 :=
    Real.norm_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc1) (by positivity))
      (pow_nonneg hd_pos.le 3))
  rw [hcoeff]
  calc (4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3) * ‖innerSL ℝ x‖
    _ ≤ (4 * 1 * ((R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ))) /
          (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3) * ((R : ℝ) * (1 + ‖x‖ ^ 2 / (R : ℝ))) := by
        gcongr
    _ = 4 * (R : ℝ) ^ 2 / (1 + ‖x‖ ^ 2 / (R : ℝ)) := by field_simp [hd_pos.ne']
    _ ≤ 4 * (R : ℝ) ^ 2 := div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

private lemma abs_fderiv_cutoffQuartic_apply_le {D : ℕ} {R : ℕ} (hR : 1 ≤ R) {K : ℝ} (hK : 0 ≤ K)
    {x w : EuclideanSpace ℝ (Fin D)} (hw : ‖w‖ ≤ K * (1 + ‖x‖)) :
    |fderiv ℝ (cutoffQuartic R) x w| ≤ (8 * K) * cutoffQuartic R x := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  rw [(hasFDerivAt_cutoffQuartic hR x).fderiv, smul_apply,
    innerSL_apply_apply, smul_eq_mul, abs_mul]
  have hd_ge1 : 1 ≤ 1 + ‖x‖ ^ 2 / (R : ℝ) := le_add_of_nonneg_right (by positivity)
  have hc1 : 0 ≤ 1 - 1 / (R : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hRr (by positivity))
  have hc2 : 1 - 1 / (R : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have habs_c : |4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3| =
      4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3 :=
    abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc1) (by positivity))
      (pow_nonneg (zero_le_one.trans hd_ge1) 3))
  have habs_in : |⟪x, w⟫| ≤ ‖x‖ * (K * (1 + ‖x‖)) :=
    (abs_real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg x))
  have hxw : ‖x‖ * (1 + ‖x‖) ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
  rw [habs_c]
  calc (4 * (1 - 1 / (R : ℝ)) * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3) * |⟪x, w⟫|
    _ ≤ (4 * 1 * (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3) *
          (K * (2 * (1 + ‖x‖ ^ 2))) := by
        refine mul_le_mul (by gcongr) (habs_in.trans ?_) (abs_nonneg _) (by positivity)
        calc ‖x‖ * (K * (1 + ‖x‖)) = K * (‖x‖ * (1 + ‖x‖)) := by ring
          _ ≤ K * (2 * (1 + ‖x‖ ^ 2)) := mul_le_mul_of_nonneg_left hxw hK
    _ = (8 * K) * ((1 + ‖x‖ ^ 2) ^ 2 / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 3) := by ring
    _ ≤ (8 * K) * ((1 + ‖x‖ ^ 2) ^ 2 / (1 + ‖x‖ ^ 2 / (R : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
          (by positivity) ?_) (by positivity)
        exact pow_le_pow_right₀ hd_ge1 (by norm_num)
    _ = (8 * K) * cutoffQuartic R x := by dsimp only [cutoffQuartic]; rw [div_pow]

theorem uniform_quartic_moment_of_isContinuityEquation
    {P_prior : Matrix (Fin D) (Fin D) ℝ} (m₀ : EuclideanSpace ℝ (Fin D))
    {P₀ : Matrix (Fin D) (Fin D) ℝ}
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))} {T K_v : ℝ} (hT : 0 ≤ T) (hKv : 0 ≤ K_v)
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hν_init : (ν 0 : Measure (EuclideanSpace ℝ (Fin D))) = multivariateGaussian m₀ P₀)
    (hν_pde : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure (EuclideanSpace ℝ (Fin D))))
      (fun s x ↦ aldiDrift Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D))) x) 0 T)
    (hv_bd : ∀ s ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin D),
      ‖aldiDrift Φ d m_prior P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D))) x‖ ≤
        K_v * (1 + ‖x‖)) :
    ∃ B4 : ℝ, 0 ≤ B4 ∧ ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 + ‖x‖ ^ 2) ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, (1 + ‖x‖ ^ 2) ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ B4 := by
  let C₄ := 8 * K_v
  have hC4 : 0 ≤ C₄ := by positivity
  let M0 : ℝ := ∫ x, (1 + ‖x‖ ^ 2) ^ 2 ∂(multivariateGaussian m₀ P₀)
  have hM0_int : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 + ‖x‖ ^ 2) ^ 2)
      (multivariateGaussian m₀ P₀) := by
    have h4 := (IsGaussian.memLp_id (multivariateGaussian m₀ P₀) 4 (by simp)).integrable_norm_pow
      (by norm_num : (4 : ℕ) ≠ 0)
    simp only [id_eq] at h4
    have hmeas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 + ‖x‖ ^ 2) ^ 2)
        (multivariateGaussian m₀ P₀) :=
      ((continuous_const.add (continuous_norm.pow 2)).pow 2).aestronglyMeasurable
    refine ((integrable_const (2 : ℝ)).add (h4.const_mul 2)).mono' hmeas
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply,
      show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (1 - ‖x‖ ^ 2)]
  have hM0_nn : 0 ≤ M0 := integral_nonneg fun _ ↦ sq_nonneg _
  let B4 := Real.exp (C₄ * T) * M0
  have h_cutoff_bd : ∀ (R : ℕ), 1 ≤ R → ∀ s ∈ Set.Icc 0 T,
      ∫ x, cutoffQuartic R x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ B4 := by
    intro R hR s hs
    let g_bcf : EuclideanSpace ℝ (Fin D) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (cutoffQuartic R)
        (contDiff_cutoffQuartic hR).continuous ((R : ℝ) ^ 2) fun x ↦ by
        rw [Real.norm_of_nonneg (cutoffQuartic_nonneg R x)]
        exact cutoffQuartic_le hR x
    let f : ℝ → ℝ := fun t ↦ ∫ x, cutoffQuartic R x ∂(ν t : Measure (EuclideanSpace ℝ (Fin D)))
    have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
      (FiniteMeasure.continuous_integral_boundedContinuousFunction g_bcf).continuousOn.comp
        hν_cont (mapsTo_univ _ _)
    have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ integral_nonneg fun _ ↦ cutoffQuartic_nonneg R _
    let u : ℝ × EuclideanSpace ℝ (Fin D) → ℝ := fun q ↦ cutoffQuartic R q.2
    have hu_cd : ContDiff ℝ 1 u := (contDiff_cutoffQuartic hR).comp contDiff_snd
    have hu_bd : ∀ q, ‖u q‖ ≤ (R : ℝ) ^ 2 := fun q ↦ by
      rw [Real.norm_of_nonneg (cutoffQuartic_nonneg R q.2)]; exact cutoffQuartic_le hR q.2
    have h_snd_norm : ‖ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin D))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
        rw [one_mul]; exact norm_snd_le p
    have hu_fd : ∀ q : ℝ × EuclideanSpace ℝ (Fin D),
        HasFDerivAt u ((fderiv ℝ (cutoffQuartic R) q.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin D)))) q := fun q ↦
      ((contDiff_cutoffQuartic hR).differentiable one_ne_zero q.2).hasFDerivAt.comp q
        hasFDerivAt_snd
    have hDu_bd : ∀ q, ‖fderiv ℝ u q‖ ≤ 4 * (R : ℝ) ^ 2 := fun q ↦ by
      rw [(hu_fd q).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_left h_snd_norm
          (norm_nonneg _)).trans_eq (mul_one _) |>.trans (fderiv_cutoffQuartic_norm_le hR q.2))
    have hf_ineq : ∀ t ∈ Set.Icc 0 T, f t ≤ f 0 + C₄ * ∫ r in (0 : ℝ)..t, f r := by
      intro t ht
      have heq := hν_pde.intervalIntegral_integral_fderiv_eq_sub hν_cont hu_cd hu_bd hDu_bd
        ⟨le_rfl, hT⟩ ht
      have hfd_u : ∀ r (x : EuclideanSpace ℝ (Fin D)), fderiv ℝ u (r, x)
          (1, aldiDrift Φ d m_prior P_prior (ν r : Measure (EuclideanSpace ℝ (Fin D))) x) =
          fderiv ℝ (cutoffQuartic R) x
            (aldiDrift Φ d m_prior P_prior (ν r : Measure (EuclideanSpace ℝ (Fin D))) x) :=
        fun r x ↦ by simp [(hu_fd (r, x)).fderiv]
      have hrhs : ∫ r in (0 : ℝ)..t, ∫ x, fderiv ℝ u (r, x) (1, aldiDrift Φ d m_prior P_prior
          (ν r : Measure (EuclideanSpace ℝ (Fin D))) x)
          ∂(ν r : Measure (EuclideanSpace ℝ (Fin D))) ≤ ∫ r in (0 : ℝ)..t, C₄ * f r := by
        refine intervalIntegral.integral_mono_on ht.1 ?_
          (((hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).const_mul C₄).intervalIntegrable_of_Icc
            ht.1) fun r hr ↦ ?_
        · have hint_f : IntervalIntegrable (fun r ↦ ∫ x, fderiv ℝ u (r, x)
              (1, aldiDrift Φ d m_prior P_prior (ν r : Measure (EuclideanSpace ℝ (Fin D))) x)
              ∂(ν r : Measure (EuclideanSpace ℝ (Fin D)))) volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
              (hν_pde.integrableOn_integral_fderiv_of_norm_fderiv_le hDu_bd)
          exact hint_f.mono_set (by
            rw [Set.uIcc_of_le hT, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
        · have hint_lhs : Integrable (fun x ↦ fderiv ℝ u (r, x)
              (1, aldiDrift Φ d m_prior P_prior (ν r : Measure (EuclideanSpace ℝ (Fin D))) x))
              (ν r : Measure (EuclideanSpace ℝ (Fin D))) := by
            simp_rw [hfd_u r]
            have hv_meas : Measurable (fun x ↦
                aldiDrift Φ d m_prior P_prior (ν r : Measure (EuclideanSpace ℝ (Fin D))) x) :=
              hν_pde.measurable_velocity.comp (measurable_const.prodMk measurable_id)
            have hfd_cont : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦
                fderiv ℝ (cutoffQuartic R) x) :=
              (contDiff_cutoffQuartic hR).continuous_fderiv one_ne_zero
            have hmeas : Measurable (fun x ↦ fderiv ℝ (cutoffQuartic R) x
                (aldiDrift Φ d m_prior P_prior (ν r : Measure (EuclideanSpace ℝ (Fin D))) x)) :=
              ((hfd_cont.comp continuous_fst).clm_apply continuous_snd).measurable.comp
                (measurable_id.prodMk hv_meas)
            refine Integrable.of_bound hmeas.aestronglyMeasurable (C₄ * (R : ℝ) ^ 2)
              (.of_forall fun x ↦ ?_)
            rw [Real.norm_eq_abs]
            exact (abs_fderiv_cutoffQuartic_apply_le hR hKv
              (hv_bd r ⟨hr.1, hr.2.trans ht.2⟩ x)).trans
              (mul_le_mul_of_nonneg_left (cutoffQuartic_le hR x) hC4)
          refine (integral_mono hint_lhs ((g_bcf.integrable _).const_mul C₄) fun x ↦ ?_).trans_eq
            (integral_const_mul C₄ _)
          rw [hfd_u r x]
          exact (le_abs_self _).trans
            (abs_fderiv_cutoffQuartic_apply_le hR hKv (hv_bd r ⟨hr.1, hr.2.trans ht.2⟩ x))
      rw [heq, sub_le_iff_le_add'] at hrhs
      simpa only [intervalIntegral.integral_const_mul] using hrhs
    let H : ℝ → ℝ := fun t ↦ Real.exp (-C₄ * t) * (f 0 + C₄ * ∫ r in (0 : ℝ)..t, f r)
    have hH_cont : ContinuousOn H (Set.Icc 0 T) :=
      (Continuous.rexp (continuous_const.mul continuous_id :
        Continuous fun r : ℝ ↦ -C₄ * r)).continuousOn.mul
        (continuousOn_const.add (continuousOn_const.mul
          (Set.uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval'
            (hf_cont.intervalIntegrable_of_Icc hT) Set.left_mem_uIcc)))
    have hH_deriv : ∀ t ∈ interior (Set.Icc 0 T),
        HasDerivWithinAt H (Real.exp (-C₄ * t) * C₄ *
          (f t - (f 0 + C₄ * ∫ r in (0 : ℝ)..t, f r))) (interior (Set.Icc 0 T)) t := by
      intro t ht
      rw [interior_Icc] at ht
      have hprim : HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..r, f y) (f t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hf_cont.mono (Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
          ((hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
          (hf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      have hexp : HasDerivAt (fun r ↦ Real.exp (-C₄ * r)) (-C₄ * Real.exp (-C₄ * t)) t :=
        (((hasDerivAt_id t).const_mul (-C₄)).exp).congr_deriv (by simp only [id_eq]; ring)
      have hmul := hexp.mul ((hasDerivAt_const t (f 0)).add (hprim.const_mul C₄))
      refine hmul.hasDerivWithinAt.congr_deriv ?_
      simp only [Pi.add_apply]; ring
    have hH_nonpos : ∀ t ∈ interior (Set.Icc 0 T),
        Real.exp (-C₄ * t) * C₄ * (f t - (f 0 + C₄ * ∫ r in (0 : ℝ)..t, f r)) ≤ 0 := by
      intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hC4)
        (sub_nonpos.mpr (hf_ineq t (Set.Ioo_subset_Icc_self ht)))
    have hH_anti :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hH_cont hH_deriv hH_nonpos
    have hHs : H s ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ hs hs.1
    have hH0 : H 0 = f 0 := by simp [H]
    rw [hH0] at hHs
    have hf_le : f s ≤ Real.exp (C₄ * s) * f 0 := by
      calc f s ≤ f 0 + C₄ * ∫ r in (0 : ℝ)..s, f r := hf_ineq s hs
        _ = Real.exp (C₄ * s) * H s := by
            dsimp only [H]
            rw [← mul_assoc, ← Real.exp_add, show C₄ * s + -C₄ * s = 0 by ring, Real.exp_zero,
              one_mul]
        _ ≤ Real.exp (C₄ * s) * f 0 := mul_le_mul_of_nonneg_left hHs (Real.exp_pos _).le
    have hf0_le : f 0 ≤ M0 := by
      dsimp only [f, M0]; rw [hν_init]
      exact integral_mono (g_bcf.integrable _) hM0_int (cutoffQuartic_le_one_add_sq_sq R)
    exact hf_le.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC4))
      hf0_le (hf_nn 0) (Real.exp_pos _).le)
  refine ⟨B4, by positivity, fun s hs ↦ ?_⟩
  let g_seq : ℕ → EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (cutoffQuartic (n + 1) x)
  have hg_meas : ∀ n, Measurable (g_seq n) := fun n ↦
    (contDiff_cutoffQuartic (by omega : 1 ≤ n + 1)).continuous.measurable.ennreal_ofReal
  have hg_mono : Monotone g_seq := fun m n hmn x ↦ ENNReal.ofReal_le_ofReal <| by
    dsimp only [cutoffQuartic]
    have hmn_r : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiv_le : ‖x‖ ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ ‖x‖ ^ 2 / ((m + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm_pos hmn_r
    have hden_le : 1 + ‖x‖ ^ 2 / ((n + 1 : ℕ) : ℝ) ≤ 1 + ‖x‖ ^ 2 / ((m + 1 : ℕ) : ℝ) :=
      add_le_add_right hdiv_le 1
    have hfrac_le : (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / ((m + 1 : ℕ) : ℝ)) ≤
        (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    exact pow_le_pow_left₀ (by positivity) hfrac_le 2
  have hg_lim : ∀ x, Tendsto (fun n ↦ g_seq n x) atTop
      (𝓝 (ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2))) := fun x ↦ by
    refine ENNReal.tendsto_ofReal ?_
    have hdiv : Tendsto (fun n : ℕ ↦ (1 + ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2 / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 ((1 + ‖x‖ ^ 2) / (1 + 0))) := by
      refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by norm_num)
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [cutoffQuartic] using hdiv.pow 2
  have hlin_lim : Tendsto
      (fun n ↦ ∫⁻ x, g_seq n x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2)
        ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hg_meas n).aemeasurable)
      (Eventually.of_forall fun x ⦃_ _⦄ hmn ↦ hg_mono hmn x)
      (Eventually.of_forall hg_lim)
  have hlin_bd : ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2)
      ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ ENNReal.ofReal B4 := by
    refine le_of_tendsto hlin_lim (Eventually.of_forall fun n ↦ ?_)
    have hint_n : Integrable (cutoffQuartic (n + 1)) (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
      (BoundedContinuousFunction.ofNormedAddCommGroup (cutoffQuartic (n + 1))
        (contDiff_cutoffQuartic (by omega : 1 ≤ n + 1)).continuous (((n + 1 : ℕ) : ℝ) ^ 2)
        fun x ↦ by rw [Real.norm_of_nonneg (cutoffQuartic_nonneg _ x)]; exact
          cutoffQuartic_le (by omega) x).integrable _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall (cutoffQuartic_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (h_cutoff_bd (n + 1) (by omega) s hs)
  have hfin : ∫⁻ x, ‖(1 + ‖x‖ ^ 2) ^ 2‖ₑ ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) < ∞ := by
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact hlin_bd.trans_lt ENNReal.ofReal_lt_top
  have hint_full : Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 + ‖x‖ ^ 2) ^ 2)
      (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
    ⟨((continuous_const.add (continuous_norm.pow 2)).pow 2).aestronglyMeasurable, hfin⟩
  refine ⟨hint_full, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_full (.of_forall fun _ ↦ sq_nonneg _)]
  exact hlin_bd

private lemma continuousOn_integral_of_bound_one_add_sq
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))} {T B4 : ℝ}
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hm4 : ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 + ‖x‖ ^ 2) ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, (1 + ‖x‖ ^ 2) ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ B4)
    {φ : EuclideanSpace ℝ (Fin D) → ℝ} (hφ_cont : Continuous φ) (hφ_bd : ∀ x, |φ x| ≤ 1 + ‖x‖ ^ 2) :
    ContinuousOn (fun s ↦ ∫ x, φ x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) := by
  let χ : ℕ → EuclideanSpace ℝ (Fin D) → ℝ := fun n x ↦
    max (0 : ℝ) (min 1 (2 - ‖x‖ / ((n + 1 : ℕ) : ℝ)))
  have hχ_cont : ∀ n, Continuous (χ n) := fun n ↦
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const _)))
  have hχ_01 : ∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1 := fun n x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_1 : ∀ (n : ℕ) {x : EuclideanSpace ℝ (Fin D)}, ‖x‖ ≤ (n + 1 : ℕ) → χ n x = 1 := by
    intro n x hx
    have hdiv : ‖x‖ / ((n + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hx
    simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ 2 - ‖x‖ / ((n + 1 : ℕ) : ℝ)),
      max_eq_right zero_le_one]
  have hχ_0 : ∀ (n : ℕ) {x : EuclideanSpace ℝ (Fin D)},
      2 * ((n + 1 : ℕ) : ℝ) ≤ ‖x‖ → χ n x = 0 := by
    intro n x hx
    have hdiv : 2 ≤ ‖x‖ / ((n + 1 : ℕ) : ℝ) := (le_div_iff₀ (by positivity)).mpr hx
    simp only [χ, min_eq_right (by linarith : 2 - ‖x‖ / ((n + 1 : ℕ) : ℝ) ≤ 1),
      max_eq_left (by linarith : 2 - ‖x‖ / ((n + 1 : ℕ) : ℝ) ≤ 0)]
  let F : ℕ → ℝ → ℝ := fun n s ↦ ∫ x, χ n x * φ x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))
  have hF_cont : ∀ n, ContinuousOn (F n) (Set.Icc 0 T) := fun n ↦ by
    let g_bcf : EuclideanSpace ℝ (Fin D) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ χ n x * φ x)
        ((hχ_cont n).mul hφ_cont) (1 + (2 * ((n + 1 : ℕ) : ℝ)) ^ 2) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hx : ‖x‖ < 2 * ((n + 1 : ℕ) : ℝ)
        · have h1 : |χ n x| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_01 n x).1], (hχ_01 n x).2⟩
          have h2 : |φ x| ≤ 1 + (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := (hφ_bd x).trans <| by gcongr
          calc |χ n x| * |φ x| ≤ 1 * (1 + (2 * ((n + 1 : ℕ) : ℝ)) ^ 2) :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        · rw [hχ_0 n (not_lt.mp hx), abs_zero, zero_mul]; positivity
    exact (FiniteMeasure.continuous_integral_boundedContinuousFunction g_bcf).continuousOn.comp
      hν_cont (mapsTo_univ _ _)
  have h_unif : TendstoUniformlyOn F
      (fun s ↦ ∫ x, φ x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim : Tendsto (fun n : ℕ ↦ B4 / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop
        (by norm_num) |>.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
    filter_upwards [hlim (gt_mem_nhds hε)] with n hn s hs
    have hint_φ : Integrable φ (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
      (hm4 s hs).1.mono' hφ_cont.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact (hφ_bd x).trans (by nlinarith [sq_nonneg (‖x‖ ^ 2)]))
    have hint_χ : Integrable (fun x ↦ χ n x * φ x)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
      hint_φ.mono ((hχ_cont n).mul hφ_cont).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_01 n x).1]
        exact (mul_le_mul_of_nonneg_right (hχ_01 n x).2 (abs_nonneg _)).trans_eq (one_mul _))
    rw [Real.dist_eq, show (∫ x, φ x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) - F n s =
        ∫ x, (1 - χ n x) * φ x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) by
      dsimp only [F]; rw [← integral_sub hint_φ hint_χ]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)]
    have htail : ‖∫ x, (1 - χ n x) * φ x ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))‖ ≤
        B4 / (1 + ((n + 1 : ℕ) : ℝ) ^ 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ x, ‖(1 - χ n x) * φ x‖ ≤
          ((1 + ‖x‖ ^ 2) ^ 2) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2) := fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_01 n x).2)]
        by_cases hx : ‖x‖ ≤ ((n + 1 : ℕ) : ℝ)
        · rw [hχ_1 n hx, sub_self, zero_mul]; positivity
        · have hxgt : ((n + 1 : ℕ) : ℝ) < ‖x‖ := not_le.mp hx
          have h3 : 1 + ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ‖x‖ ^ 2 :=
            add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hxgt.le 2)
          calc (1 - χ n x) * |φ x|
            _ ≤ 1 * (1 + ‖x‖ ^ 2) :=
                mul_le_mul (sub_le_self 1 (hχ_01 n x).1) (hφ_bd x) (abs_nonneg _) zero_le_one
            _ = (1 + ‖x‖ ^ 2) * 1 := by ring
            _ ≤ (1 + ‖x‖ ^ 2) * ((1 + ‖x‖ ^ 2) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left ((one_le_div (by positivity)).mpr h3) (by positivity)
            _ = ((1 + ‖x‖ ^ 2) ^ 2) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
      have hint_sub : Integrable (fun x ↦ ‖(1 - χ n x) * φ x‖)
          (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
        (hint_φ.sub hint_χ).norm.congr (.of_forall fun x ↦ by
          change ‖φ x - χ n x * φ x‖ = ‖(1 - χ n x) * φ x‖; congr 1; ring)
      calc ∫ x, ‖(1 - χ n x) * φ x‖ ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))
        _ ≤ ∫ x, ((1 + ‖x‖ ^ 2) ^ 2) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)
              ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
            integral_mono hint_sub ((hm4 s hs).1.div_const _) hpt
        _ = (∫ x, (1 + ‖x‖ ^ 2) ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) /
              (1 + ((n + 1 : ℕ) : ℝ) ^ 2) := integral_div _ _
        _ ≤ B4 / (1 + ((n + 1 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (hm4 s hs).2 (by positivity)
    exact (Real.norm_eq_abs _ ▸ htail).trans_lt hn
  exact h_unif.continuousOn (.of_forall hF_cont)

theorem continuousOn_driftLinOf_and_driftShiftOf (P_prior : Matrix (Fin D) (Fin D) ℝ)
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))} {T B4 : ℝ} (_hB4 : 0 ≤ B4)
    (hprob : ∀ s ∈ Set.Icc 0 T, (ν s : Measure (EuclideanSpace ℝ (Fin D))) Set.univ = 1)
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hm4 : ∀ s ∈ Set.Icc 0 T,
      Integrable (fun x : EuclideanSpace ℝ (Fin D) ↦ (1 + ‖x‖ ^ 2) ^ 2)
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) ∧
      ∫ x, (1 + ‖x‖ ^ 2) ^ 2 ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))) ≤ B4) :
    ContinuousOn (fun s ↦ driftLinOf Φ P_prior (ν s : Measure (EuclideanSpace ℝ (Fin D))))
        (Set.Icc 0 T) ∧
      ContinuousOn (fun s ↦ driftShiftOf Φ d m_prior P_prior
        (ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) := by
  have hm_cont : ContinuousOn (fun s ↦ measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D))))
      (Set.Icc 0 T) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ ?_)
    have hcoord : ContinuousOn (fun s ↦ ∫ x, x i ∂(ν s : Measure (EuclideanSpace ℝ (Fin D))))
        (Set.Icc 0 T) :=
      continuousOn_integral_of_bound_one_add_sq hν_cont hm4
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous fun x ↦
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans
            (by nlinarith [sq_nonneg (‖x‖ - 1)])
    refine hcoord.congr fun s hs ↦ ?_
    have hint : Integrable id (ν s : Measure (EuclideanSpace ℝ (Fin D))) :=
      (hm4 s hs).1.mono' (continuous_id (X := EuclideanSpace ℝ (Fin D))).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [id_eq]; exact (by nlinarith [sq_nonneg (‖x‖ - 1)] : ‖x‖ ≤ 1 + ‖x‖ ^ 2).trans
            (by nlinarith [sq_nonneg (‖x‖ ^ 2)]))
    rw [measureMean_def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint).symm
  have hcov_cont : ContinuousOn (fun s ↦ TauCeti.covMatrix
      (ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) := by
    refine continuous_id.matrixOf.comp_continuousOn <| continuousOn_pi.mpr fun i ↦
      continuousOn_pi.mpr fun j ↦ ?_
    have hprod : ContinuousOn (fun s ↦
        ∫ x, x i * x j ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) :=
      continuousOn_integral_of_bound_one_add_sq hν_cont hm4
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) fun x ↦ by
          rw [abs_mul]
          exact (mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i)
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x j) (abs_nonneg _)
            (norm_nonneg x)).trans (by linarith [sq_nonneg ‖x‖])
    have hi : ContinuousOn (fun s ↦
        ∫ x, x i ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) :=
      continuousOn_integral_of_bound_one_add_sq hν_cont hm4
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous fun x ↦
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans
            (by nlinarith [sq_nonneg (‖x‖ - 1)])
    have hj : ContinuousOn (fun s ↦
        ∫ x, x j ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) :=
      continuousOn_integral_of_bound_one_add_sq hν_cont hm4
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous fun x ↦
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x j).trans
            (by nlinarith [sq_nonneg (‖x‖ - 1)])
    refine (hprod.sub (hi.mul hj)).congr fun s hs ↦ ?_
    have : IsProbabilityMeasure (ν s : Measure (EuclideanSpace ℝ (Fin D))) := ⟨hprob s hs⟩
    have hmem2 : ∀ k : Fin D, MemLp (fun x : EuclideanSpace ℝ (Fin D) ↦ x k) 2
        (ν s : Measure (EuclideanSpace ℝ (Fin D))) := fun k ↦
      (memLp_two_iff_integrable_sq (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.aestronglyMeasurable
        ).mpr ((hm4 s hs).1.mono'
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.pow 2).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hk : (x k) ^ 2 ≤ ‖x‖ ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x k))
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x k) 2
          change (x k) ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 2
          nlinarith [sq_nonneg (‖x‖ ^ 2)]))
    rw [TauCeti.covMatrix_apply, covariance_eq_sub (hmem2 i) (hmem2 j)]; rfl
  have hprob_coord_cont : ∀ n : Fin N,
      Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ logisticProb Φ x n) := fun n ↦
    (lipschitzWith_sigmoid.continuous.comp
      (continuous_id.inner continuous_const)).congr fun x ↦ (logisticProb_apply Φ x n).symm
  have hy_cont : ContinuousOn (fun s ↦ measureExp (ν s : Measure (EuclideanSpace ℝ (Fin D)))
      (logisticProb Φ)) (Set.Icc 0 T) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun n ↦ ?_)
    have hn : ContinuousOn (fun s ↦
        ∫ x, logisticProb Φ x n ∂(ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) :=
      continuousOn_integral_of_bound_one_add_sq hν_cont hm4 (hprob_coord_cont n) fun x ↦ by
        rw [logisticProb_apply, abs_of_pos (Real.sigmoid_pos _)]
        exact (Real.sigmoid_lt_one _).le.trans (by linarith [sq_nonneg ‖x‖])
    refine hn.congr fun s hs ↦ ?_
    have hint : Integrable (logisticProb Φ) (ν s : Measure (EuclideanSpace ℝ (Fin D))) := by
      have : IsFiniteMeasure (ν s : Measure (EuclideanSpace ℝ (Fin D))) := inferInstance
      have hcont_lp : Continuous (logisticProb Φ) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.comp
          (continuous_pi hprob_coord_cont)
      exact Integrable.of_bound hcont_lp.aestronglyMeasurable (Real.sqrt N)
        (.of_forall fun x ↦ norm_logisticProb_le Φ x)
    rw [measureExp_def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) n).integral_comp_comm hint).symm
  have hR_cont : ContinuousOn (fun s ↦ measureExpMat (ν s : Measure (EuclideanSpace ℝ (Fin D)))
      (logisticWeightMat Φ)) (Set.Icc 0 T) := by
    simp_rw [measureExpMat_def]
    refine continuous_id.matrixOf.comp_continuousOn <| continuousOn_pi.mpr fun i ↦
      continuousOn_pi.mpr fun j ↦ ?_
    by_cases hij : i = j
    · subst hij
      refine (continuousOn_integral_of_bound_one_add_sq hν_cont hm4
        (φ := fun x ↦ logisticProb Φ x i * (1 - logisticProb Φ x i))
        ((hprob_coord_cont i).mul (continuous_const.sub (hprob_coord_cont i))) fun x ↦ by
          rw [abs_of_nonneg (mul_nonneg
            (logisticProb_pos Φ x i).le (sub_nonneg.mpr (logisticProb_lt_one Φ x i).le)),
            logisticProb_apply]
          exact (sigmoid_mul_one_sub_le _).trans (by linarith [sq_nonneg ‖x‖])).congr
        fun s _ ↦ by simp_rw [logisticWeightMat_apply_self]
    · simp_rw [logisticWeightMat_apply_ne Φ _ hij, integral_zero]; exact continuousOn_const
  have hconj : Continuous (fun R : Matrix (Fin N) (Fin N) ℝ ↦ Φ * R * Φᵀ) :=
    continuous_id.matrixOf.comp <| continuous_pi fun i ↦ continuous_pi fun k ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finset_sum_aux Finset.univ fun r _ ↦ (continuous_finset_sum_aux Finset.univ
        fun l _ ↦ (continuous_const (y := Φ i l)).mul (continuous_id.matrix_elem l r)).mul
        (continuous_const (y := Φ k r))
  refine ⟨?_, ?_⟩
  · exact (continuousOn_const.sub ((hcov_cont.mul ((hconj.comp_continuousOn hR_cont).add
      continuousOn_const)).const_smul (1 / 2 : ℝ))).congr fun _ _ ↦ rfl
  · simp_rw [driftShiftOf, aldiDrift_def, measureCov_def]
    have hlin_app : ∀ {m n : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
        {v : ℝ → EuclideanSpace ℝ (Fin n)},
        ContinuousOn A (Set.Icc 0 T) → ContinuousOn v (Set.Icc 0 T) →
        ContinuousOn (fun s ↦ (A s).toEuclideanLin (v s)) (Set.Icc 0 T) := fun {m _ _ _} hA hv ↦
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i ↦ continuousOn_finset_sum_aux Finset.univ fun j _ ↦
          ((continuous_id.matrix_elem i j).comp_continuousOn hA).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hv))
    have h_zero_sub_m : ContinuousOn
        (fun s ↦ 0 - measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D)))) (Set.Icc 0 T) :=
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin D)))).sub hm_cont
    have h_R_phi : ContinuousOn (fun s ↦
        (measureExpMat (ν s : Measure _) (logisticWeightMat Φ)).toEuclideanLin
          (Φᵀ.toEuclideanLin (0 - measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D))))))
        (Set.Icc 0 T) :=
      hlin_app hR_cont
        (Φᵀ.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn h_zero_sub_m)
    have h_y_term : ContinuousOn (fun s ↦
        (2 : ℝ) • (measureExp (ν s : Measure _) (logisticProb Φ) - d)) (Set.Icc 0 T) :=
      (continuousOn_const (c := (2 : ℝ))).smul (hy_cont.sub (continuousOn_const (c := d)))
    have h_phi_term : ContinuousOn (fun s ↦
        Φ.toEuclideanLin
          ((measureExpMat (ν s : Measure _) (logisticWeightMat Φ)).toEuclideanLin
            (Φᵀ.toEuclideanLin (0 - measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D))))) +
            (2 : ℝ) • (measureExp (ν s : Measure _) (logisticProb Φ) - d))) (Set.Icc 0 T) :=
      Φ.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn (h_R_phi.add h_y_term)
    have h_prior_term : ContinuousOn (fun s ↦
        P_prior⁻¹.toEuclideanLin
          (0 + measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D))) - (2 : ℝ) • m_prior))
        (Set.Icc 0 T) :=
      P_prior⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn
        (((continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin D)))).add hm_cont).sub
          continuousOn_const)
    have h_P_term : ContinuousOn (fun s ↦
        (TauCeti.covMatrix (ν s : Measure _)).toEuclideanLin
          (Φ.toEuclideanLin
            ((measureExpMat (ν s : Measure _) (logisticWeightMat Φ)).toEuclideanLin
              (Φᵀ.toEuclideanLin (0 - measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D))))) +
              (2 : ℝ) • (measureExp (ν s : Measure _) (logisticProb Φ) - d)) +
            P_prior⁻¹.toEuclideanLin
              (0 + measureMean (ν s : Measure (EuclideanSpace ℝ (Fin D))) - (2 : ℝ) • m_prior)))
        (Set.Icc 0 T) :=
      hlin_app hcov_cont (h_phi_term.add h_prior_term)
    exact ((continuousOn_const (c := -(1 / 2 : ℝ))).smul h_P_term).add
      ((continuousOn_const (c := (1 / 2 : ℝ))).smul h_zero_sub_m)

private def sepSmoothSubmonoid (D : ℕ) : Submonoid (EuclideanSpace ℝ (Fin D) →ᵇ ℝ) where
  carrier := { g : EuclideanSpace ℝ (Fin D) →ᵇ ℝ |
    ContDiff ℝ 1 (g : EuclideanSpace ℝ (Fin D) → ℝ) ∧
    ∃ C : ℝ, ∀ z : EuclideanSpace ℝ (Fin D), ‖fderiv ℝ g z‖ * (1 + ‖z‖) ≤ C }
  one_mem' := ⟨contDiff_const, 0, fun z ↦ by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hg₁_cd, C₁, hg₁_bd⟩ ⟨hg₂_cd, C₂, hg₂_bd⟩
    refine ⟨hg₁_cd.mul hg₂_cd, ‖g₁‖ * C₂ + ‖g₂‖ * C₁, fun z ↦ ?_⟩
    have hfd : fderiv ℝ (fun y ↦ g₁ y * g₂ y) z =
        g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z :=
      ((hg₁_cd.differentiable one_ne_zero z).hasFDerivAt.mul
        (hg₂_cd.differentiable one_ne_zero z).hasFDerivAt).fderiv
    change ‖fderiv ℝ (fun y ↦ g₁ y * g₂ y) z‖ * (1 + ‖z‖) ≤ _
    rw [hfd]
    have htri : ‖g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z‖ ≤
        ‖g₁‖ * ‖fderiv ℝ g₂ z‖ + ‖g₂‖ * ‖fderiv ℝ g₁ z‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (g₁.norm_coe_le_norm z) (norm_nonneg _)
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (g₂.norm_coe_le_norm z) (norm_nonneg _)
    calc ‖g₁ z • fderiv ℝ g₂ z + g₂ z • fderiv ℝ g₁ z‖ * (1 + ‖z‖)
      _ ≤ (‖g₁‖ * ‖fderiv ℝ g₂ z‖ + ‖g₂‖ * ‖fderiv ℝ g₁ z‖) * (1 + ‖z‖) :=
          mul_le_mul_of_nonneg_right htri (by positivity)
      _ = ‖g₁‖ * (‖fderiv ℝ g₂ z‖ * (1 + ‖z‖)) + ‖g₂‖ * (‖fderiv ℝ g₁ z‖ * (1 + ‖z‖)) := by ring
      _ ≤ ‖g₁‖ * C₂ + ‖g₂‖ * C₁ :=
          add_le_add (mul_le_mul_of_nonneg_left (hg₂_bd z) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hg₁_bd z) (norm_nonneg _))

private lemma sepSmoothSubmonoid_separates {D : ℕ}
    {x y : EuclideanSpace ℝ (Fin D)} (hxy : x ≠ y) :
    ∃ g ∈ sepSmoothSubmonoid D, g x ≠ g y := by
  let fn : EuclideanSpace ℝ (Fin D) → ℝ := fun z ↦ Real.exp (-‖z - x‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin D) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup fn (by fun_prop) 1 fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (sq_nonneg _)
  have hg_cd : ContDiff ℝ 1 (g : EuclideanSpace ℝ (Fin D) → ℝ) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.exp
  have hg_bd : ∃ C : ℝ, ∀ z : EuclideanSpace ℝ (Fin D), ‖fderiv ℝ g z‖ * (1 + ‖z‖) ≤ C := by
    refine ⟨4 * (1 + ‖x‖), fun z ↦ ?_⟩
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin D) ↦ -‖w - x‖ ^ 2)
        ((-2 : ℝ) • innerSL ℝ (z - x)) z :=
      (((hasFDerivAt_id z).sub_const x).norm_sq).neg.congr_fderiv (by ext w; simp [two_smul])
    have hfd : HasFDerivAt fn ((-2 * Real.exp (-‖z - x‖ ^ 2)) • innerSL ℝ (z - x)) z :=
      (hsq.exp).congr_fderiv (by ext w; simp; ring)
    change ‖fderiv ℝ fn z‖ * (1 + ‖z‖) ≤ 4 * (1 + ‖x‖)
    rw [hfd.fderiv, norm_smul, norm_mul, norm_neg, Real.norm_of_nonneg zero_le_two,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hin : ‖innerSL ℝ (z - x)‖ ≤ ‖z - x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦
        by rw [innerSL_apply_apply]; exact norm_inner_le_norm _ _
    have hexp : (1 + ‖z - x‖ ^ 2) * Real.exp (-‖z - x‖ ^ 2) ≤ 1 := by
      have hle := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (‖z - x‖ ^ 2))
        (Real.exp_pos (-‖z - x‖ ^ 2)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm] at hle
    have hzn : 1 + ‖z‖ ≤ 1 + ‖z - x‖ + ‖x‖ := by
      have htr := norm_add_le (z - x) x
      rw [sub_add_cancel] at htr; linarith
    have hux : ‖z - x‖ ≤ 1 + ‖z - x‖ ^ 2 := by nlinarith [sq_nonneg (‖z - x‖ - 1)]
    have hpoly : ‖z - x‖ * (1 + ‖z - x‖ + ‖x‖) ≤ 2 * ((1 + ‖x‖) * (1 + ‖z - x‖ ^ 2)) := by
      nlinarith [norm_nonneg (z - x), norm_nonneg x, sq_nonneg ‖z - x‖]
    calc (2 * Real.exp (-‖z - x‖ ^ 2)) * ‖innerSL ℝ (z - x)‖ * (1 + ‖z‖)
      _ ≤ (2 * Real.exp (-‖z - x‖ ^ 2)) * ‖z - x‖ * (1 + ‖z - x‖ + ‖x‖) := by gcongr
      _ = 2 * (‖z - x‖ * (1 + ‖z - x‖ + ‖x‖)) * Real.exp (-‖z - x‖ ^ 2) := by ring
      _ ≤ 2 * (2 * ((1 + ‖x‖) * (1 + ‖z - x‖ ^ 2))) * Real.exp (-‖z - x‖ ^ 2) := by gcongr
      _ = 4 * (1 + ‖x‖) * ((1 + ‖z - x‖ ^ 2) * Real.exp (-‖z - x‖ ^ 2)) := by ring
      _ ≤ 4 * (1 + ‖x‖) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 4 * (1 + ‖x‖) := mul_one _
  refine ⟨g, ⟨hg_cd, hg_bd⟩, ?_⟩
  change Real.exp (-‖x - x‖ ^ 2) ≠ Real.exp (-‖y - x‖ ^ 2)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
  exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy.symm)))))

private lemma global_bound_of_const_outside_Icc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (hT : 0 ≤ T) {f f' : ℝ → X} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hleft : ∀ s < -1, f' s = 0) (hright : ∀ s, T + 1 < s → f' s = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, ‖f s‖ ≤ B := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := T + 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hcl : ∀ s < -1, f s = f (-2) := fun s hs ↦
    Convex.is_const_of_fderivWithin_eq_zero (convex_Iio (-1 : ℝ))
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Iio.uniqueDiffWithinAt ht) (hf t).differentiableAt,
          (hf t).hasFDerivAt.fderiv]; simp [hleft t ht]) hs (by norm_num : (-2 : ℝ) < -1)
  have hcr : ∀ s, T + 1 < s → f s = f (T + 2) := fun s hs ↦
    Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi (T + 1))
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt ht) (hf t).differentiableAt,
          (hf t).hasFDerivAt.fderiv]; simp [hright t ht]) hs (by linarith : T + 1 < T + 2)
  refine ⟨max B0 0, le_max_right _ _, fun s ↦ ?_⟩
  rcases lt_or_ge s (-1) with hs1 | hs1
  · rw [hcl s hs1]; exact (hB0 (-2) ⟨le_rfl, by linarith⟩).trans (le_max_left _ _)
  · rcases lt_or_ge (T + 1) s with hs2 | hs2
    · rw [hcr s hs2]; exact (hB0 (T + 2) ⟨by linarith, le_rfl⟩).trans (le_max_left _ _)
    · exact (hB0 s ⟨by linarith, by linarith⟩).trans (le_max_left _ _)

theorem clampedPropagator_eq_gaussian
    {L_ν : ℝ → Matrix (Fin D) (Fin D) ℝ} {c_ν : ℝ → EuclideanSpace ℝ (Fin D)}
    {ν : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin D))} {T : ℝ} (hT : 0 ≤ T)
    (m₀ : EuclideanSpace ℝ (Fin D)) {P₀ : Matrix (Fin D) (Fin D) ℝ} (hP₀ : P₀.PosSemidef)
    (hL_cont : ContinuousOn L_ν (Set.Icc 0 T))
    (hc_cont : ContinuousOn c_ν (Set.Icc 0 T))
    (hν_cont : ContinuousOn ν (Set.Icc 0 T))
    (hν_init : (ν 0 : Measure (EuclideanSpace ℝ (Fin D))) = multivariateGaussian m₀ P₀)
    {v : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hv_eq : ∀ s ∈ Set.Icc 0 T, ∀ x, v s x = (L_ν s).toEuclideanLin x + c_ν s)
    (hν_pde : TauCeti.IsContinuityEquation (fun s ↦ (ν s : Measure (EuclideanSpace ℝ (Fin D))))
      v 0 T) :
    ∃ (M : ℝ → Matrix (Fin D) (Fin D) ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin D)),
      M 0 = 1 ∧ γ 0 = 0 ∧
      ContinuousOn M (Set.Icc 0 T) ∧ ContinuousOn γ (Set.Icc 0 T) ∧
      (∀ s ∈ Set.Icc 0 T, IsUnit (M s)) ∧
      (∀ s ∈ Set.Icc 0 T, HasDerivAt M (L_ν s * M s) s) ∧
      (∀ s ∈ Set.Icc 0 T, HasDerivAt γ ((L_ν s).toEuclideanLin (γ s) + c_ν s) s) ∧
      (∀ s ∈ Set.Icc 0 T, (ν s : Measure (EuclideanSpace ℝ (Fin D))) =
        multivariateGaussian ((M s).toEuclideanLin m₀ + γ s) (M s * P₀ * (M s)ᵀ)) := by
  open scoped Matrix.Norms.Frobenius in
  let clampT : ℝ → ℝ := fun s ↦ min (max s 0) T
  have hclamp_cont : Continuous clampT :=
    (continuous_id.max continuous_const).min continuous_const
  have hclamp_mem : ∀ s, clampT s ∈ Set.Icc 0 T := fun s ↦
    ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hclamp_eq : ∀ s ∈ Set.Icc 0 T, clampT s = s := fun s hs ↦ by
    simp only [clampT, max_eq_left hs.1, min_eq_left hs.2]
  let χ_T : ℝ → ℝ := fun s ↦ max (0 : ℝ) (min 1 (min (s + 1) (T + 1 - s)))
  have hχ_cont : Continuous χ_T :=
    continuous_const.max (continuous_const.min ((continuous_id.add continuous_const).min
      (continuous_const.sub continuous_id)))
  have hχ_one : ∀ s ∈ Set.Icc 0 T, χ_T s = 1 := fun s hs ↦ by
    have h1 : 1 ≤ min (s + 1) (T + 1 - s) := le_min (by linarith [hs.1]) (by linarith [hs.2])
    simp [χ_T, min_eq_left h1]
  have hχ_zero : ∀ s, s ∉ Set.Icc (-1 : ℝ) (T + 1) → χ_T s = 0 := fun s hs ↦ by
    have hmin : min (s + 1) (T + 1 - s) ≤ 0 := by
      rcases not_and_or.mp hs with hs1 | hs2
      · exact (min_le_left _ _).trans (by linarith [not_le.mp hs1])
      · exact (min_le_right _ _).trans (by linarith [not_le.mp hs2])
    simp [χ_T, min_eq_right (hmin.trans zero_le_one), max_eq_left hmin]
  let L_cut : ℝ → Matrix (Fin D) (Fin D) ℝ := fun s ↦ χ_T s • L_ν (clampT s)
  let c_cut : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ χ_T s • c_ν (clampT s)
  have hLc_cont : Continuous L_cut := hχ_cont.smul (hL_cont.comp_continuous hclamp_cont hclamp_mem)
  have hcc_cont : Continuous c_cut := hχ_cont.smul (hc_cont.comp_continuous hclamp_cont hclamp_mem)
  have hL_eq : ∀ s ∈ Set.Icc 0 T, L_cut s = L_ν s := fun s hs ↦ by
    simp [L_cut, hχ_one s hs, hclamp_eq s hs]
  have hc_eq : ∀ s ∈ Set.Icc 0 T, c_cut s = c_ν s := fun s hs ↦ by
    simp [c_cut, hχ_one s hs, hclamp_eq s hs]
  obtain ⟨KL, hKL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hL_cont.norm
  obtain ⟨Kc, hKc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc_cont.norm
  let KL_op := max KL 0
  let B_c := max Kc 0
  have hLcut_bd : ∀ s, ‖L_cut s‖ ≤ KL_op := fun s ↦ by
    by_cases hχ0 : χ_T s = 0
    · simp [L_cut, hχ0, KL_op]
    · rw [show L_cut s = χ_T s • L_ν (clampT s) from rfl, norm_smul,
        Real.norm_of_nonneg (le_max_left _ _)]
      have hχ1 : χ_T s ≤ 1 := max_le zero_le_one (min_le_left _ _)
      exact (mul_le_mul hχ1 ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hKL _ (hclamp_mem s)))
        (norm_nonneg _) zero_le_one).trans ((one_mul _).trans_le (le_max_left _ _))
  have hccut_bd : ∀ s, ‖c_cut s‖ ≤ B_c := fun s ↦ by
    by_cases hχ0 : χ_T s = 0
    · simp [c_cut, hχ0, B_c]
    · rw [show c_cut s = χ_T s • c_ν (clampT s) from rfl, norm_smul,
        Real.norm_of_nonneg (le_max_left _ _)]
      have hχ1 : χ_T s ≤ 1 := max_le zero_le_one (min_le_left _ _)
      exact (mul_le_mul hχ1 ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hKc _ (hclamp_mem s)))
        (norm_nonneg _) zero_le_one).trans ((one_mul _).trans_le (le_max_left _ _))
  let F_M : ℝ → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ := fun s X ↦ L_cut s * X
  let F_Minv : ℝ → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ := fun s X ↦ -X * L_cut s
  let F_γ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun s y ↦ (L_cut s).toEuclideanLin y + c_cut s
  have hFM_cont : Continuous (Function.uncurry F_M) :=
    (hLc_cont.comp continuous_fst).mul continuous_snd
  have hFMinv_cont : Continuous (Function.uncurry F_Minv) :=
    (continuous_snd.neg).mul (hLc_cont.comp continuous_fst)
  have hFγ_cont : Continuous (Function.uncurry F_γ) :=
    (continuous_toEuclideanLin_apply_aux (hLc_cont.comp continuous_fst) continuous_snd).add
      (hcc_cont.comp continuous_fst)
  have hFM_lip : ∀ s : ℝ, ∀ X Y, ‖F_M s X - F_M s Y‖ ≤ KL_op * ‖X - Y‖ := fun s X Y ↦ by
    dsimp only [F_M]; rw [← Matrix.mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hLcut_bd s) (norm_nonneg _))
  have hFMinv_lip : ∀ s : ℝ, ∀ X Y, ‖F_Minv s X - F_Minv s Y‖ ≤ KL_op * ‖X - Y‖ := fun s X Y ↦ by
    dsimp only [F_Minv]
    rw [show -X * L_cut s - -Y * L_cut s = -(X - Y) * L_cut s from calc
      -X * L_cut s - -Y * L_cut s = -(X * L_cut s) - -(Y * L_cut s) := by
        rw [Matrix.neg_mul, Matrix.neg_mul]
      _ = (Y - X) * L_cut s := by rw [Matrix.sub_mul]; abel
      _ = -(X - Y) * L_cut s := by rw [← neg_sub X Y, Matrix.neg_mul]]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_neg, mul_comm]; exact mul_le_mul_of_nonneg_right (hLcut_bd s) (norm_nonneg _)
  have hFγ_lip : ∀ s : ℝ, ∀ x y, ‖F_γ s x - F_γ s y‖ ≤ KL_op * ‖x - y‖ := fun s x y ↦ by
    dsimp only [F_γ]; rw [add_sub_add_right_eq_sub, ← map_sub]
    refine (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (matOpNorm_le_matFrobNorm _).trans ((matFrobNorm_def (L_cut s)).symm ▸ hLcut_bd s)
  let M : ℝ → Matrix (Fin D) (Fin D) ℝ := ODE.nonautFlowGlobal F_M 0 1
  let M_inv : ℝ → Matrix (Fin D) (Fin D) ℝ := ODE.nonautFlowGlobal F_Minv 0 1
  let γ : ℝ → EuclideanSpace ℝ (Fin D) := ODE.nonautFlowGlobal F_γ 0 0
  have hM0 : M 0 = 1 := ODE.nonautFlowGlobal_init F_M 0 1
  have hMinv0 : M_inv 0 = 1 := ODE.nonautFlowGlobal_init F_Minv 0 1
  have hγ0 : γ 0 = 0 := ODE.nonautFlowGlobal_init F_γ 0 0
  have hM_deriv : ∀ s, HasDerivAt M (L_cut s * M s) s := fun s ↦
    ODE.hasDerivAt_nonautFlowGlobal hFM_cont hFM_lip 0 1 s
  have hMinv_deriv : ∀ s, HasDerivAt M_inv (-M_inv s * L_cut s) s := fun s ↦
    ODE.hasDerivAt_nonautFlowGlobal hFMinv_cont hFMinv_lip 0 1 s
  have hγ_deriv : ∀ s, HasDerivAt γ ((L_cut s).toEuclideanLin (γ s) + c_cut s) s := fun s ↦
    ODE.hasDerivAt_nonautFlowGlobal hFγ_cont hFγ_lip 0 0 s
  have hMinv_mul : ∀ s, M_inv s * M s = 1 := fun s ↦ by
    have hconst : ∀ t, HasDerivAt (fun r ↦ M_inv r * M r) 0 t := fun t ↦
      (hasDerivAt_matrix_mul_aux (hMinv_deriv t) (hM_deriv t)).congr_deriv (by
        simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
    simpa [hMinv0, hM0] using is_const_of_deriv_eq_zero
      (fun t ↦ (hconst t).differentiableAt) (fun t ↦ (hconst t).deriv) s 0
  have hM_mul : ∀ s, M s * M_inv s = 1 := fun s ↦ _root_.mul_eq_one_comm.mp (hMinv_mul s)
  have hM_cont : Continuous M := continuous_iff_continuousAt.mpr fun s ↦ (hM_deriv s).continuousAt
  have hMinv_cont : Continuous M_inv :=
    continuous_iff_continuousAt.mpr fun s ↦ (hMinv_deriv s).continuousAt
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_deriv s).continuousAt
  have hMinv_cd : ContDiff ℝ 1 M_inv := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hMinv_deriv s).differentiableAt,
     ((hMinv_cont.neg).mul hLc_cont).congr fun s ↦ (hMinv_deriv s).deriv.symm⟩
  have hγ_cd : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hγ_deriv s).differentiableAt,
     ((continuous_toEuclideanLin_apply_aux hLc_cont hγ_cont).add hcc_cont).congr fun s ↦
       (hγ_deriv s).deriv.symm⟩
  obtain ⟨B_M, hBM_nn, hM_bd⟩ := global_bound_of_const_outside_Icc hT hM_deriv
    (fun s hs ↦ by simp [L_cut, hχ_zero s (fun h ↦ absurd h.1 (not_le.mpr hs))])
    (fun s hs ↦ by simp [L_cut, hχ_zero s (fun h ↦ absurd h.2 (not_le.mpr hs))])
  obtain ⟨B_Minv, hBMinv_nn, hMinv_bd⟩ := global_bound_of_const_outside_Icc hT hMinv_deriv
    (fun s hs ↦ by simp [L_cut, hχ_zero s (fun h ↦ absurd h.1 (not_le.mpr hs))])
    (fun s hs ↦ by simp [L_cut, hχ_zero s (fun h ↦ absurd h.2 (not_le.mpr hs))])
  obtain ⟨B_γ, hBγ_nn, hγ_bd⟩ := global_bound_of_const_outside_Icc hT hγ_deriv
    (fun s hs ↦ by simp [L_cut, c_cut, hχ_zero s (fun h ↦ absurd h.1 (not_le.mpr hs))])
    (fun s hs ↦ by simp [L_cut, c_cut, hχ_zero s (fun h ↦ absurd h.2 (not_le.mpr hs))])
  let E := EuclideanSpace ℝ (Fin D)
  let matCLM : Matrix (Fin D) (Fin D) ℝ →L[ℝ] (E →L[ℝ] E) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
        map_add' := fun A B ↦ by ext x i; simp
        map_smul' := fun c A ↦ by ext x i; simp }
      1 fun A ↦ by
        change ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 * ‖A‖
        rw [one_mul, ← matOpNorm_eq_opNorm_toContinuousLinearMap, ← matFrobNorm_def]
        exact matOpNorm_le_matFrobNorm A
  let Ψ : ℝ × E → E := fun q ↦ (M_inv q.1).toEuclideanLin (q.2 - γ q.1)
  have hΨ_cd : ContDiff ℝ 1 (fun q : ℝ × E ↦ matCLM (M_inv q.1) (q.2 - γ q.1)) :=
    ((matCLM.contDiff.of_le le_top).comp (hMinv_cd.comp contDiff_fst)).clm_apply
      (contDiff_snd.sub (hγ_cd.comp contDiff_fst))
  let DΨ : ℝ × E → (ℝ × E →L[ℝ] E) := fun q ↦
    -(ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ E)
        ((M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin q.2 + c_cut q.1))) +
      (matCLM (M_inv q.1)).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hΨ_fderiv : ∀ q, HasFDerivAt Ψ (DΨ q) q := fun q ↦ by
    have hraw := (matCLM.hasFDerivAt.comp q ((hMinv_deriv q.1).hasFDerivAt.comp q
      hasFDerivAt_fst)).clm_apply
      (hasFDerivAt_snd.sub ((hγ_deriv q.1).hasFDerivAt.comp q hasFDerivAt_fst))
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun ⟨ds, dy⟩ ↦ ?_)
    have hsm : ∀ (c : ℝ) (A : Matrix (Fin D) (Fin D) ℝ),
        (c • A).toEuclideanLin = c • A.toEuclideanLin := fun c A ↦ by
      ext x j; simp [Matrix.toLpLin_apply, smul_eq_mul]
    have h1 : matCLM (ds • (-M_inv q.1 * L_cut q.1)) (q.2 - γ q.1) =
        -(ds • ((M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (q.2 - γ q.1)))) := by
      change (ds • (-M_inv q.1 * L_cut q.1)).toEuclideanLin (q.2 - γ q.1) = _
      rw [hsm, LinearMap.smul_apply, Matrix.neg_mul, map_neg, LinearMap.neg_apply,
        toEuclideanLin_mul_aux, LinearMap.comp_apply, smul_neg]
    have h2 : matCLM (M_inv q.1) (dy - ds • ((L_cut q.1).toEuclideanLin (γ q.1) + c_cut q.1)) =
        (M_inv q.1).toEuclideanLin dy -
          ds • (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (γ q.1) + c_cut q.1) := by
      change (M_inv q.1).toEuclideanLin _ = _; rw [map_sub, map_smul]
    dsimp only [DΨ]
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.flip_apply,
      neg_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      Function.comp_apply, Pi.sub_apply]
    change matCLM (M_inv q.1) (dy - ds • ((L_cut q.1).toEuclideanLin (γ q.1) + c_cut q.1)) +
      matCLM (ds • (-M_inv q.1 * L_cut q.1)) (q.2 - γ q.1) =
      -(ds • (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin q.2 + c_cut q.1)) +
        (M_inv q.1).toEuclideanLin dy
    have hsub : (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (q.2 - γ q.1)) +
        (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (γ q.1) + c_cut q.1) =
        (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin q.2 + c_cut q.1) := by
      rw [← map_add]; congr 1; rw [map_sub]; abel
    rw [h1, h2, add_comm]
    calc -(ds • (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (q.2 - γ q.1))) +
          ((M_inv q.1).toEuclideanLin dy -
            ds • (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (γ q.1) + c_cut q.1))
      _ = -(ds • ((M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (q.2 - γ q.1)) +
            (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin (γ q.1) + c_cut q.1))) +
          (M_inv q.1).toEuclideanLin dy := by rw [smul_add]; abel
      _ = _ := by rw [hsub]
  have hDΨ_zero : ∀ s x,
      DΨ (s, x) (1, (L_cut s).toEuclideanLin x + c_cut s) = 0 := fun s x ↦ by
    change -((1 : ℝ) • (M_inv s).toEuclideanLin ((L_cut s).toEuclideanLin x + c_cut s)) +
      (M_inv s).toEuclideanLin ((L_cut s).toEuclideanLin x + c_cut s) = 0
    rw [one_smul, neg_add_cancel]
  let C_Ψ : ℝ := B_Minv * (KL_op * (B_M + B_γ) + B_c) + B_Minv
  have hCΨ_nn : 0 ≤ C_Ψ := by positivity
  have hDΨ_bd : ∀ q, ‖DΨ q‖ ≤ C_Ψ * (1 + ‖Ψ q‖) := fun q ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨ds, dy⟩ ↦ ?_
    set z := Ψ q
    have hq2 : q.2 = (M q.1).toEuclideanLin z + γ q.1 := by
      dsimp only [z, Ψ]
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, hM_mul q.1, Matrix.toLpLin_one,
        LinearMap.id_apply, sub_add_cancel]
    have hq2_norm : ‖q.2‖ ≤ B_M * ‖z‖ + B_γ := by
      rw [hq2]; refine (norm_add_le _ _).trans (add_le_add ?_ (hγ_bd q.1))
      exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right
        ((matOpNorm_le_matFrobNorm _).trans ((matFrobNorm_def (M q.1)).symm ▸ hM_bd q.1))
        (norm_nonneg z))
    have hMinv_op : matOpNorm (M_inv q.1) ≤ B_Minv :=
      (matOpNorm_le_matFrobNorm _).trans ((matFrobNorm_def (M_inv q.1)).symm ▸ hMinv_bd q.1)
    have hdrift_norm :
        ‖(M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin q.2 + c_cut q.1)‖ ≤
          B_Minv * (KL_op * (B_M + B_γ) + B_c) * (1 + ‖z‖) := by
      have hL_op : matOpNorm (L_cut q.1) ≤ KL_op :=
        (matOpNorm_le_matFrobNorm _).trans ((matFrobNorm_def (L_cut q.1)).symm ▸ hLcut_bd q.1)
      have h1 : ‖(L_cut q.1).toEuclideanLin q.2‖ ≤ KL_op * (B_M + B_γ) * (1 + ‖z‖) := by
        refine (norm_toEuclideanLin_le _ _).trans ?_
        calc matOpNorm (L_cut q.1) * ‖q.2‖ ≤ KL_op * (B_M * ‖z‖ + B_γ) :=
            mul_le_mul hL_op hq2_norm (norm_nonneg _) (le_max_right _ _)
          _ ≤ KL_op * ((B_M + B_γ) * (1 + ‖z‖)) := by gcongr; nlinarith [norm_nonneg z]
          _ = KL_op * (B_M + B_γ) * (1 + ‖z‖) := by ring
      have h2 : ‖c_cut q.1‖ ≤ B_c * (1 + ‖z‖) := (hccut_bd q.1).trans
        (le_mul_of_one_le_right (le_max_right _ _) (by linarith [norm_nonneg z]))
      have h12 : ‖(L_cut q.1).toEuclideanLin q.2 + c_cut q.1‖ ≤
          (KL_op * (B_M + B_γ) + B_c) * (1 + ‖z‖) :=
        (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      exact (norm_toEuclideanLin_le _ _).trans
        ((mul_le_mul hMinv_op h12 (norm_nonneg _) hBMinv_nn).trans_eq (by ring))
    have hdy_norm : ‖(M_inv q.1).toEuclideanLin dy‖ ≤ B_Minv * (1 + ‖z‖) * ‖(ds, dy)‖ :=
      (norm_toEuclideanLin_le _ _).trans <| by
        calc matOpNorm (M_inv q.1) * ‖dy‖ ≤ B_Minv * ‖(ds, dy)‖ :=
            mul_le_mul hMinv_op (norm_snd_le (ds, dy)) (norm_nonneg _) hBMinv_nn
          _ ≤ B_Minv * ((1 + ‖z‖) * ‖(ds, dy)‖) := by
            gcongr; exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg z])
          _ = B_Minv * (1 + ‖z‖) * ‖(ds, dy)‖ := by ring
    have hds_norm : ‖-(ds • (M_inv q.1).toEuclideanLin ((L_cut q.1).toEuclideanLin q.2 +
        c_cut q.1))‖ ≤ B_Minv * (KL_op * (B_M + B_γ) + B_c) * (1 + ‖z‖) * ‖(ds, dy)‖ := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (Real.norm_eq_abs ds ▸ norm_fst_le (ds, dy)) hdrift_norm (norm_nonneg _)
        (norm_nonneg _)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hds_norm hdy_norm).trans_eq (by dsimp [C_Ψ]; ring))
  have hgauss : ∀ s ∈ Set.Icc 0 T, (ν s : Measure E) =
      multivariateGaussian ((M s).toEuclideanLin m₀ + γ s) (M s * P₀ * (M s)ᵀ) := by
    intro s hs
    have hcontΨ : Continuous (fun x : E ↦ Ψ (s, x)) :=
      hΨ_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hmap_eq : (ν s : Measure E).map (fun x ↦ Ψ (s, x)) = multivariateGaussian m₀ P₀ := by
      refine TauCeti.MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish
        (fun x y hxy ↦ sepSmoothSubmonoid_separates (D := D) hxy) fun g hg ↦ ?_
      rcases hg with ⟨hg_cd, C_g, hg_bd⟩
      let u : ℝ × E → ℝ := fun q ↦ g (Ψ q)
      have hu_cd : ContDiff ℝ 1 u := hg_cd.comp hΨ_cd
      have hu_bd : ∀ q, ‖u q‖ ≤ ‖g‖ := fun q ↦ g.norm_coe_le_norm (Ψ q)
      have hu_fd : ∀ q, HasFDerivAt u ((fderiv ℝ g (Ψ q)).comp (DΨ q)) q := fun q ↦
        ((hg_cd.differentiable one_ne_zero (Ψ q)).hasFDerivAt).comp q (hΨ_fderiv q)
      have hDu_bd : ∀ q, ‖fderiv ℝ u q‖ ≤ max C_g 0 * C_Ψ := fun q ↦ by
        rw [(hu_fd q).fderiv]; refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        calc ‖fderiv ℝ g (Ψ q)‖ * ‖DΨ q‖
          _ ≤ ‖fderiv ℝ g (Ψ q)‖ * (C_Ψ * (1 + ‖Ψ q‖)) :=
              mul_le_mul_of_nonneg_left (hDΨ_bd q) (norm_nonneg _)
          _ = (‖fderiv ℝ g (Ψ q)‖ * (1 + ‖Ψ q‖)) * C_Ψ := by ring
          _ ≤ max C_g 0 * C_Ψ :=
              mul_le_mul_of_nonneg_right ((hg_bd (Ψ q)).trans (le_max_left _ _)) hCΨ_nn
      have hzero_on : ∀ r ∈ Set.Ioo 0 s,
          ∫ x, fderiv ℝ u (r, x) (1, v r x) ∂(ν r : Measure E) = 0 := fun r hr ↦ by
        have hrIcc : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.le.trans hs.2⟩
        have hf0 : ∀ x, fderiv ℝ u (r, x) (1, v r x) = 0 := fun x ↦ by
          rw [(hu_fd (r, x)).fderiv, ContinuousLinearMap.comp_apply, hv_eq r hrIcc x,
            ← hL_eq r hrIcc, ← hc_eq r hrIcc, hDΨ_zero r x, map_zero]
        simp_rw [hf0, integral_zero]
      have hint_zero : ∫ r in (0 : ℝ)..s,
          ∫ x, fderiv ℝ u (r, x) (1, v r x) ∂(ν r : Measure E) = 0 := by
        rw [intervalIntegral.integral_of_le hs.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero_on
      have hdiff := hν_pde.intervalIntegral_integral_fderiv_eq_sub hν_cont hu_cd hu_bd hDu_bd
        ⟨le_rfl, hT⟩ hs
      rw [hint_zero] at hdiff
      have hdiff' : ∫ x, u (s, x) ∂(ν s : Measure E) = ∫ x, u (0, x) ∂(ν 0 : Measure E) :=
        eq_of_sub_eq_zero hdiff.symm
      have hinit : ∫ x, u (0, x) ∂(ν 0 : Measure E) = ∫ x, g x ∂(multivariateGaussian m₀ P₀) := by
        rw [hν_init]; exact integral_congr_ae (.of_forall fun x ↦ by simp [u, Ψ, hMinv0, hγ0])
      rw [integral_map hcontΨ.aemeasurable g.continuous.aestronglyMeasurable]
      exact hdiff'.trans hinit
    have hback : (ν s : Measure E) =
        ((ν s : Measure E).map (fun x ↦ Ψ (s, x))).map
          (fun z ↦ (M s).toEuclideanLin z + γ s) := by
      have hcontA : Continuous (fun z : E ↦ (M s).toEuclideanLin z + γ s) :=
        (M s).toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const
      rw [Measure.map_map hcontA.measurable hcontΨ.measurable]
      have hid : (fun z : E ↦ (M s).toEuclideanLin z + γ s) ∘ (fun x : E ↦ Ψ (s, x)) = id := by
        ext x i; change ((M s).toEuclideanLin ((M_inv s).toEuclideanLin (x - γ s)) + γ s) i = x i
        rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, hM_mul s, Matrix.toLpLin_one,
          LinearMap.id_apply, sub_add_cancel]
      rw [hid, Measure.map_id]
    rw [hback, hmap_eq, TauCeti.Probability.map_affine_multivariateGaussian m₀ hP₀ (M s) (γ s)]
  refine ⟨M, γ, hM0, hγ0, hM_cont.continuousOn, hγ_cont.continuousOn,
    fun s _ ↦ ⟨⟨M s, M_inv s, hM_mul s, hMinv_mul s⟩, rfl⟩,
    fun s hs ↦ (hM_deriv s).congr_deriv (by rw [hL_eq s hs]),
    fun s hs ↦ (hγ_deriv s).congr_deriv (by rw [hL_eq s hs, hc_eq s hs]), hgauss⟩

open scoped Matrix.Norms.Frobenius in
theorem ker_conj_eq_of_inv_linear_ode
    {M L Q : ℝ → Matrix (Fin D) (Fin D) ℝ} {P₀ : Matrix (Fin D) (Fin D) ℝ}
    {T BQ : ℝ} (_hT : 0 ≤ T) (hP₀ : P₀.IsSymm) (hM0 : M 0 = 1)
    (hM_cont : ContinuousOn M (Set.Icc 0 T))
    (hM_unit : ∀ s ∈ Set.Icc 0 T, IsUnit (M s))
    (hM_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt M (L s * M s) s)
    (hL_eq : ∀ s ∈ Set.Icc 0 T,
      L s = (1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • ((M s * P₀ * (M s)ᵀ) * Q s))
    (hQ_symm : ∀ s ∈ Set.Icc 0 T, (Q s).IsSymm)
    (hQ_bd : ∀ s ∈ Set.Icc 0 T, matOpNorm (Q s) ≤ BQ) :
    ∀ s ∈ Set.Icc 0 T,
      LinearMap.ker (M s * P₀ * (M s)ᵀ).toEuclideanLin = LinearMap.ker P₀.toEuclideanLin := by
  let E := EuclideanSpace ℝ (Fin D)
  let S₀ := LinearMap.ker P₀.toEuclideanLin
  obtain ⟨BM, hBM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hM_cont.norm
  let K_lip : ℝ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * (matOpNorm P₀ * max BM 0 ^ 2 * max BQ 0)
  let K_nn : ℝ≥0 := ⟨K_lip, by have := matOpNorm_nonneg P₀; positivity⟩
  let A_w : ℝ → Matrix (Fin D) (Fin D) ℝ := fun s ↦
    (1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ) -
      (1 / 2 : ℝ) • (P₀ * (M s)ᵀ * Q s * M s)
  have hAw_bd : ∀ s ∈ Set.Icc 0 T, matOpNorm (A_w s) ≤ K_lip := fun s hs ↦ by
    have hM_op : matOpNorm (M s) ≤ max BM 0 := (matOpNorm_le_matFrobNorm _).trans
      (((matFrobNorm_def (M s)).symm ▸ ((le_abs_self _).trans
        (Real.norm_eq_abs _ ▸ hBM s hs))).trans (le_max_left _ _))
    have hMT_op : matOpNorm (M s)ᵀ ≤ max BM 0 := by rw [matOpNorm_transpose]; exact hM_op
    have hQ_op : matOpNorm (Q s) ≤ max BQ 0 := (hQ_bd s hs).trans (le_max_left _ _)
    have h1_le : matOpNorm (1 : Matrix (Fin D) (Fin D) ℝ) ≤ 1 := by
      rw [matOpNorm_eq_opNorm_toContinuousLinearMap, Matrix.toLpLin_one]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin D))
    have hprod_op : matOpNorm (P₀ * (M s)ᵀ * Q s * M s) ≤
        matOpNorm P₀ * max BM 0 ^ 2 * max BQ 0 := by
      have hP := matOpNorm_nonneg P₀; have hMs := matOpNorm_nonneg (M s)
      have hMTs := matOpNorm_nonneg (M s)ᵀ; have hQs := matOpNorm_nonneg (Q s)
      calc matOpNorm (P₀ * (M s)ᵀ * Q s * M s)
        _ ≤ matOpNorm (P₀ * (M s)ᵀ * Q s) * matOpNorm (M s) := matOpNorm_mul_le _ _
        _ ≤ (matOpNorm (P₀ * (M s)ᵀ) * matOpNorm (Q s)) * matOpNorm (M s) :=
            mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) hMs
        _ ≤ ((matOpNorm P₀ * matOpNorm (M s)ᵀ) * matOpNorm (Q s)) * matOpNorm (M s) := by
            gcongr; exact matOpNorm_mul_le _ _
        _ ≤ ((matOpNorm P₀ * max BM 0) * max BQ 0) * max BM 0 := by gcongr
        _ = matOpNorm P₀ * max BM 0 ^ 2 * max BQ 0 := by ring
    calc matOpNorm (A_w s)
      _ ≤ matOpNorm ((1 / 2 : ℝ) • (1 : Matrix (Fin D) (Fin D) ℝ)) +
          matOpNorm ((1 / 2 : ℝ) • (P₀ * (M s)ᵀ * Q s * M s)) := matOpNorm_sub_le _ _
      _ = (1 / 2 : ℝ) * matOpNorm (1 : Matrix (Fin D) (Fin D) ℝ) +
          (1 / 2 : ℝ) * matOpNorm (P₀ * (M s)ᵀ * Q s * M s) := by
          rw [matOpNorm_smul, matOpNorm_smul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (matOpNorm P₀ * max BM 0 ^ 2 * max BQ 0) := by gcongr
      _ = K_lip := by ring
  have h_map_sub : ∀ s ∈ Set.Icc 0 T, S₀.map (M s)ᵀ.toEuclideanLin ≤ S₀ := by
    intro s hs v hv; rcases hv with ⟨u, hu, rfl⟩
    let w : ℝ → E := fun t ↦ P₀.toEuclideanLin ((M t)ᵀ.toEuclideanLin u)
    have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
      P₀.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn <|
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm.continuous.comp_continuousOn
          (continuousOn_pi.mpr fun i ↦ continuousOn_finset_sum_aux Finset.univ fun j _ ↦
            ((continuous_id.matrix_elem j i).comp_continuousOn hM_cont).mul continuousOn_const)
    have hw_deriv : ∀ t ∈ Set.Ico 0 T,
        HasDerivWithinAt w ((A_w t).toEuclideanLin (w t)) (Ici t) t := by
      intro t ht
      have ht' : t ∈ Set.Icc 0 T := Ico_subset_Icc_self ht
      have hMT : HasDerivAt (fun r ↦ (M r)ᵀ) (L t * M t)ᵀ t :=
        hasDerivAt_matrix_iff_aux.mpr fun j i ↦
          (hasDerivAt_matrix_iff_aux.mp (hM_deriv t ht')) i j
      have hMTu : HasDerivAt (fun r ↦ (M r)ᵀ.toEuclideanLin u)
          ((L t * M t)ᵀ.toEuclideanLin u) t := by
        have h := hasDerivAt_matrix_iff_aux.mp hMT
        have hraw : HasDerivAt (fun r i ↦ ∑ j : Fin D, (M r)ᵀ i j * u j)
            (fun i ↦ ∑ j : Fin D, (L t * M t)ᵀ i j * u j) t :=
          hasDerivAt_pi.mpr fun i ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).mul_const (u j)
        have hclm := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)
          ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hraw
        have heq1 : (fun r ↦ (M r)ᵀ.toEuclideanLin u) = fun r ↦
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm
              (fun i ↦ ∑ j : Fin D, (M r)ᵀ i j * u j) := by
          ext r i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; rfl
        have heq2 : (L t * M t)ᵀ.toEuclideanLin u =
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).symm
              (fun i ↦ ∑ j : Fin D, (L t * M t)ᵀ i j * u j) := by
          ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; rfl
        rw [heq1, heq2]; exact hclm
      have hw_d : HasDerivAt w (P₀.toEuclideanLin ((L t * M t)ᵀ.toEuclideanLin u)) t :=
        P₀.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hMTu
      have hLT : (L t)ᵀ = (1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • (Q t * (M t * P₀ * (M t)ᵀ)) := by
        rw [hL_eq t ht', Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.transpose_mul, (hQ_symm t ht').eq, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hP₀.eq, Matrix.mul_assoc]
      have halg : P₀.toEuclideanLin ((L t * M t)ᵀ.toEuclideanLin u) =
          (A_w t).toEuclideanLin (w t) := by
        rw [Matrix.transpose_mul, hLT]
        dsimp only [w, A_w]
        simp only [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux]
        refine congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M.toEuclideanLin u) ?_
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      exact (hw_d.congr_deriv halg).hasDerivWithinAt
    have hw_eq0 : Set.EqOn w (fun _ ↦ 0) (Set.Icc 0 T) :=
      ODE_solution_unique_of_mem_Icc_right (v := fun t x ↦ (A_w t).toEuclideanLin x)
        (s := fun _ ↦ Set.univ)
        (fun t ht ↦ LipschitzOnWith.of_dist_le_mul (K := K_nn) fun x _ y _ ↦ by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right
            (hAw_bd t (Ico_subset_Icc_self ht)) (norm_nonneg _)))
        hw_cont hw_deriv (fun _ _ ↦ trivial) continuousOn_const
        (fun t _ ↦ by simpa using hasDerivWithinAt_const t (Ici t) (0 : E))
        (fun _ _ ↦ trivial)
        (by dsimp only [w]; rw [hM0, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply]
            exact LinearMap.mem_ker.mp hu)
    exact LinearMap.mem_ker.mpr (hw_eq0 hs)
  intro s hs
  obtain ⟨unit_s, hunit_eq⟩ := hM_unit s hs
  let N_s := unit_s.inv
  have hNM : N_s * M s = 1 := by rw [← hunit_eq]; exact unit_s.inv_mul
  have hMN : M s * N_s = 1 := by rw [← hunit_eq]; exact unit_s.mul_inv
  have hMT_inj : Function.Injective (M s)ᵀ.toEuclideanLin := by
    intro x y hxy
    have h1 := congrArg (N_sᵀ).toEuclideanLin hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← toEuclideanLin_mul_aux,
      ← Matrix.transpose_mul, hMN, Matrix.transpose_one, Matrix.toLpLin_one,
      LinearMap.id_apply, LinearMap.id_apply] at h1
  let eMT : E ≃ₗ[ℝ] E :=
    { toFun := (M s)ᵀ.toEuclideanLin, invFun := N_sᵀ.toEuclideanLin
      map_add' := fun x y ↦ map_add _ x y, map_smul' := fun c x ↦ map_smul _ c x
      left_inv := fun x ↦ by
        rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, ← Matrix.transpose_mul,
          hMN, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, ← Matrix.transpose_mul,
          hNM, Matrix.transpose_one, Matrix.toLpLin_one, LinearMap.id_apply] }
  have h_map_eq : S₀.map (M s)ᵀ.toEuclideanLin = S₀ :=
    Submodule.eq_of_le_of_finrank_eq (h_map_sub s hs) (LinearEquiv.finrank_map_eq eMT S₀)
  ext u
  constructor
  · intro hu
    have h1 : (M s * P₀ * (M s)ᵀ).toEuclideanLin u = 0 := LinearMap.mem_ker.mp hu
    have h2 : P₀.toEuclideanLin ((M s)ᵀ.toEuclideanLin u) = 0 := by
      have h3 := congrArg N_s.toEuclideanLin h1
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hNM, Matrix.one_mul, map_zero, toEuclideanLin_mul_aux,
        LinearMap.comp_apply] at h3
      exact h3
    have hmem : (M s)ᵀ.toEuclideanLin u ∈ S₀.map (M s)ᵀ.toEuclideanLin :=
      h_map_eq.symm ▸ (LinearMap.mem_ker.mpr h2)
    rcases hmem with ⟨w, hw, hwu⟩
    rwa [← hMT_inj hwu]
  · intro hu
    have hmem : (M s)ᵀ.toEuclideanLin u ∈ S₀ := h_map_sub s hs ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker] at hmem ⊢
    rw [toEuclideanLin_mul_aux, toEuclideanLin_mul_aux, LinearMap.comp_apply, LinearMap.comp_apply,
      hmem, map_zero]

end ContinuityPDEHelpers

end Papers.arxiv_2309_04742
