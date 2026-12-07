module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piotr Bartman, Anna Ochal, and Mircea Sofonea, "Duality Arguments in the Analysis of a
Viscoelastic Contact Problem", arXiv:2309.04356 (v1, 2023-09-08),
https://arxiv.org/abs/2309.04356v1. Original paper copyright (c) 2023 Piotr Bartman, Anna Ochal,
and Mircea Sofonea, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.HistoryDependent.Operator
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2309_04356.FunctionSpaces

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Formulations, Viscoelastic Constitutive Operators, and Duality

Elasticity, compliance, Volterra relaxation, and Sofonea–Migórski resolvent operators on $V$ and
$Q$, the rigid-plastic foundation functional $j$, applied force trajectories $\mathbf{f}$,
admissible stress sets $\Sigma(t) = \Sigma_0 + \boldsymbol{\varepsilon}(\mathbf{f}(t))$, and the
pairwise equivalence of the displacement, stress, and strain variational formulations
$\mathcal{P}_1^V$, $\mathcal{P}_2^V$, and $\mathcal{P}_3^V$ of viscoelastic contact.

## Main declarations

- `Papers.arxiv_2309_04356.inner_strainLeftInverseOp_eq_inner_strainOp`, `strainTrajectory`,
  `strainLeftInverseTrajectory`, `stressElasticityOp`, `stressComplianceEquiv`,
  `displacementElasticityOp`, `stressRelaxationOp`, `displacementRelaxationOp`,
  `stressConstitutiveMap`, `stressRelaxationResolvent`, `stressInverseConstitutiveMap`,
  `stressConstitutiveHomeomorph`.
- `Papers.arxiv_2309_04356.contactFunctional`, `integrable_mul_posPart_normalTraceOp`,
  `convexOn_contactFunctional`, `exists_subgradient_contactFunctional`, `forceVector`,
  `forceTrajectory`, `admissibleStressSetZero`, `admissibleStressSet`,
  `admissibleStressSet_eq_image_add`.
- `Papers.arxiv_2309_04356.IsDisplacementSolution`, `IsStressSolution`, `IsStrainSolution`,
  `isStressSolution_of_isDisplacementSolution`, `isStrainSolution_of_isStressSolution`,
  `exists_isDisplacementSolution_of_isStrainSolution`, `RigidPlasticContactLaw`,
  `nonneg_of_rigidPlasticContactLaw`, `nonneg_inner_of_rigidPlasticContactLaw`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2309.04356v1`), Sections 3–4 and Remark 2:
- Section 3, `(3.1)`–`(3.7)`, and Section 4 (unnumbered integration-by-parts variational inequality
  between `(4.8)` and `(4.9)`): `RigidPlasticContactLaw`, `exists_rigidPlasticContactLaw`,
  `nonneg_of_rigidPlasticContactLaw`, `inner_normal_eq_of_frictionless`,
  `nonneg_inner_of_rigidPlasticContactLaw`.
- Section 3, `(3.8)`–`(3.12)`, and Section 4, `(4.1)`–`(4.4)`, `(4.10)`: `stressElasticityOp`,
  `stressComplianceEquiv`, `displacementElasticityOp`, `stressRelaxationOp`,
  `displacementRelaxationOp`, `isHistoryDependentWith_stressRelaxationOp`,
  `isHistoryDependentWith_displacementRelaxationOp`,
  `inner_displacementElasticityOp_add_displacementRelaxationOp`.
- Section 4, `(4.5)`–`(4.7)`, `(4.26)`, and Section 5, Remark 3 (time-independent admissible stress
  set $\Sigma_0$): `integrable_mul_posPart_normalTraceOp`, `contactFunctional`,
  `contactFunctional_smul_of_nonneg`, `abs_contactFunctional_sub_left_le`,
  `convexOn_contactFunctional`, `exists_subgradient_contactFunctional`, `forceVector`,
  `forceTrajectory`, `admissibleStressSetZero`, `admissibleStressSet`,
  `admissibleStressSet_eq_image_add`.
- Section 4, `(4.11)`–`(4.13)`, Propositions 4.1–4.3, Theorem 2.2, Remark 2, `(4.33)`:
  `IsDisplacementSolution`, `IsStressSolution`, `IsStrainSolution`,
  `inner_stress_add_contactFunctional_eq_of_isDisplacementSolution`,
  `isStressSolution_of_isDisplacementSolution`, `isStrainSolution_of_isStressSolution`,
  `exists_strainOp_eq_of_isStrainSolution`, `eq_strainOp_strainLeftInverseOp_of_isStrainSolution`,
  `isDisplacementSolution_strainLeftInverseTrajectory_of_isStrainSolution`,
  `exists_isDisplacementSolution_of_isStrainSolution`, `stressConstitutiveHomeomorph`,
  `forall_stress_eq_constitutive_strain_iff_integral`,
  `forall_stress_eq_constitutive_strain_iff_inverse`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open PaperLib.ContinuousMap (IsHistoryDependentWith coerciveLinearEquiv
  apply_coerciveLinearEquiv_symm coerciveLinearEquiv_symm_apply_apply
  norm_coerciveLinearEquiv_symm_apply_le norm_coerciveLinearEquiv_symm_le
  le_inner_coerciveLinearEquiv_symm_apply volterraOperator addPointwiseCLM)
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2309_04356
private lemma abs_max_zero_le (a : ℝ) : |max a 0| ≤ |a| := by
  rcases le_total a 0 with ha | ha <;> simp [ha]
private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]
private lemma max_add_zero_le (a b : ℝ) : max (a + b) 0 ≤ max a 0 + max b 0 :=
  max_le (add_le_add (le_max_left a 0) (le_max_left b 0))
    (add_nonneg (le_max_right a 0) (le_max_right b 0))
private lemma memLp_two_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh_meas : AEStronglyMeasurable h μ) (g : Lp ℝ 2 μ)
    (hle : ∀ᵐ x ∂μ, |h x| ≤ |g x|) : MemLp h 2 μ := MemLp.mono' (Lp.memLp g).norm hh_meas
    (hle.mono fun x hx ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hx)
private lemma norm_toLp_two_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) (g : Lp ℝ 2 μ) (hle : ∀ᵐ x ∂μ, |h x| ≤ |g x|) :
    ‖hh.toLp h‖ ≤ ‖g‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg g)
  rw [← Lp.integral_norm_sq_eq_norm_sq (hh.toLp h), ← Lp.integral_norm_sq_eq_norm_sq g]
  refine integral_mono_ae (Lp.memLp (hh.toLp h)).norm.integrable_sq
    (Lp.memLp g).norm.integrable_sq ?_
  filter_upwards [hh.coeFn_toLp, hle] with x hx hbx
  rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbx 2

/-! ### Section 1: Adjointness of `strainLeftInverseOp` and Trajectory Lifts -/

section StrainAdjointAndTrajectories
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {T : ℝ}
/-- Hilbert-space adjointness $(G\boldsymbol{\omega}, \mathbf{v})_V =
(\boldsymbol{\omega}, \boldsymbol{\varepsilon}(\mathbf{v}))_Q$. -/
theorem inner_strainLeftInverseOp_eq_inner_strainOp (ω : StressSpace Ω)
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ⟪strainLeftInverseOp ω, v⟫_ℝ = ⟪ω, strainOp v⟫_ℝ := by
  rw [inner_eq_inner_strainOp, strainOp_strainLeftInverseOp_eq_starProjection,
    Submodule.inner_starProjection_left_eq_right]; congr 1
  exact Submodule.starProjection_eq_self_iff.mpr <| LinearMap.mem_range.mpr ⟨v, by
    change strainIsometry v = strainOp v; rw [strainIsometry_apply, strainOp_apply]⟩
/-- Symmetric adjoint identity $(\boldsymbol{\varepsilon}(\mathbf{v}), \boldsymbol{\omega})_Q =
(\mathbf{v}, G\boldsymbol{\omega})_V$. -/
theorem inner_strainOp_eq_inner_strainLeftInverseOp
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) (ω : StressSpace Ω) :
    ⟪strainOp v, ω⟫_ℝ = ⟪v, strainLeftInverseOp ω⟫_ℝ := by
  rw [real_inner_comm, ← inner_strainLeftInverseOp_eq_inner_strainOp, real_inner_comm]
/-- Continuous-trajectory lift $\mathbf{u} \mapsto (t \mapsto
\boldsymbol{\varepsilon}(\mathbf{u}(t)))$ from $C([0, T]; V)$ to $C([0, T]; Q)$. -/
def strainTrajectory
    (u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    C(Icc (0 : ℝ) T, StressSpace Ω) := (ContinuousMap.mk strainOp strainOp.continuous).comp u
/-- Continuous-trajectory lift $\boldsymbol{\omega} \mapsto (t \mapsto G(\boldsymbol{\omega}(t)))$
from $C([0, T]; Q)$ to $C([0, T]; V)$. -/
def strainLeftInverseTrajectory (ω : C(Icc (0 : ℝ) T, StressSpace Ω)) :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  (ContinuousMap.mk strainLeftInverseOp strainLeftInverseOp.continuous).comp ω
section TrajectoryAPI
variable (u v : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (ω ω₁ ω₂ : C(Icc (0 : ℝ) T, StressSpace Ω)) (t : Icc (0 : ℝ) T)
theorem strainTrajectory_def :
    strainTrajectory u = (ContinuousMap.mk strainOp strainOp.continuous).comp u := by rfl
@[simp, grind =] theorem strainTrajectory_apply : strainTrajectory u t = strainOp (u t) := by rfl
@[simp, grind =] theorem strainTrajectory_zero : strainTrajectory (0 : C(Icc (0 : ℝ) T,
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) = 0 :=
  ContinuousMap.ext fun _ ↦ by simp
/-- `strainTrajectory` preserves trajectory addition. -/
theorem strainTrajectory_add : strainTrajectory (u + v) = strainTrajectory u + strainTrajectory v :=
  ContinuousMap.ext fun _ ↦ by simp
/-- `strainTrajectory` preserves trajectory subtraction. -/
theorem strainTrajectory_sub : strainTrajectory (u - v) = strainTrajectory u - strainTrajectory v :=
  ContinuousMap.ext fun _ ↦ by simp
/-- `strainTrajectory` preserves real scalar multiplication. -/
theorem strainTrajectory_smul (c : ℝ) : strainTrajectory (c • u) = c • strainTrajectory u :=
  ContinuousMap.ext fun _ ↦ by simp
@[simp, grind =] theorem norm_strainTrajectory : ‖strainTrajectory u‖ = ‖u‖ := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun s ↦ by
      rw [strainTrajectory_apply, norm_strainOp]; exact u.norm_coe_le_norm s)
    ((ContinuousMap.norm_le _ (norm_nonneg (strainTrajectory u))).mpr fun s ↦ by
      rw [← norm_strainOp (u s), ← strainTrajectory_apply]
      exact (strainTrajectory u).norm_coe_le_norm s)
/-- `strainTrajectory` is injective on $C([0, T]; V)$. -/
theorem strainTrajectory_injective : Function.Injective (strainTrajectory :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) →
      C(Icc (0 : ℝ) T, StressSpace Ω)) :=
  fun _ _ huv ↦ ContinuousMap.ext fun s ↦ strainOp_injective (DFunLike.congr_fun huv s)
theorem strainLeftInverseTrajectory_def : (strainLeftInverseTrajectory ω :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) =
    (ContinuousMap.mk strainLeftInverseOp strainLeftInverseOp.continuous).comp ω := by rfl
@[simp, grind =] theorem strainLeftInverseTrajectory_apply : (strainLeftInverseTrajectory ω t :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) =
    strainLeftInverseOp (ω t) := by rfl
@[simp, grind =] theorem strainLeftInverseTrajectory_strainTrajectory :
    strainLeftInverseTrajectory (strainTrajectory u) = u := ContinuousMap.ext fun _ ↦ by simp
@[simp, grind =] theorem strainLeftInverseTrajectory_zero :
    (strainLeftInverseTrajectory (0 : C(Icc (0 : ℝ) T, StressSpace Ω)) :
      C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) = 0 :=
  ContinuousMap.ext fun _ ↦ by simp
/-- `strainLeftInverseTrajectory` preserves trajectory addition. -/
theorem strainLeftInverseTrajectory_add : (strainLeftInverseTrajectory (ω₁ + ω₂) :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) =
    strainLeftInverseTrajectory ω₁ + strainLeftInverseTrajectory ω₂ :=
  ContinuousMap.ext fun _ ↦ by simp
/-- `strainLeftInverseTrajectory` preserves trajectory subtraction. -/
theorem strainLeftInverseTrajectory_sub : (strainLeftInverseTrajectory (ω₁ - ω₂) :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) =
    strainLeftInverseTrajectory ω₁ - strainLeftInverseTrajectory ω₂ :=
  ContinuousMap.ext fun _ ↦ by simp
/-- `strainLeftInverseTrajectory` is nonexpansive in the uniform norm on $C([0, T]; Q)$. -/
theorem norm_strainLeftInverseTrajectory_le : ‖(strainLeftInverseTrajectory ω :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))‖ ≤ ‖ω‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg ω)).mpr fun s ↦ by
    rw [strainLeftInverseTrajectory_apply]
    exact (norm_strainLeftInverseOp_le hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos (ω s)).trans
      (ω.norm_coe_le_norm s)
end TrajectoryAPI
end StrainAdjointAndTrajectories

/-! ### Section 2: Elasticity, Compliance, Relaxation, and Resolvent Operators -/

section StressOperators
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {T : ℝ}
/-- Stress-space elasticity operator $\widetilde{A} : Q \to Q$. -/
def stressElasticityOp (𝒜 : FourthOrderTensorSpace d Ω) : StressSpace Ω →L[ℝ] StressSpace Ω :=
  applyFourthOrderTensor 𝒜
section StressElasticityAPI
variable (𝒜 : FourthOrderTensorSpace d Ω) (σ ω τ : StressSpace Ω)
theorem stressElasticityOp_def : stressElasticityOp 𝒜 = applyFourthOrderTensor 𝒜 := by rfl
@[simp, grind =] theorem stressElasticityOp_apply (x : EuclideanSpace ℝ (Fin d)) :
    stressElasticityOp 𝒜 ω x = applyFourthOrderTensor 𝒜 ω x := by rfl
@[simp, grind =] theorem stressElasticityOp_zero_tensor :
    stressElasticityOp (0 : FourthOrderTensorSpace d Ω) = 0 := map_zero applyFourthOrderTensor
/-- Set-integral representation of $(\widetilde{A}\boldsymbol{\omega}, \boldsymbol{\tau})_Q$. -/
theorem inner_stressElasticityOp_eq_setIntegral : ⟪stressElasticityOp 𝒜 ω, τ⟫_ℝ =
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪applyFourthOrderTensor 𝒜 ω x, τ x⟫_ℝ := by
  rw [stressElasticityOp_def, inner_stressSpace_eq_setIntegral]
theorem eq_stressElasticityOp_iff : σ = stressElasticityOp 𝒜 ω ↔ ∀ τ' : StressSpace Ω,
    ⟪σ, τ'⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪applyFourthOrderTensor 𝒜 ω x, τ' x⟫_ℝ := by
  refine ⟨by rintro rfl τ'; exact inner_stressElasticityOp_eq_setIntegral 𝒜 ω τ', fun h ↦ ?_⟩
  apply ext_inner_right ℝ; intro τ'; rw [h τ', ← inner_stressElasticityOp_eq_setIntegral]
/-- Self-adjointness of `stressElasticityOp 𝒜` on `StressSpace Ω`. -/
theorem inner_stressElasticityOp_symm :
    ⟪stressElasticityOp 𝒜 ω, τ⟫_ℝ = ⟪ω, stressElasticityOp 𝒜 τ⟫_ℝ := by
  rw [stressElasticityOp_def]; exact inner_applyFourthOrderTensor_symm 𝒜 ω τ
/-- Global Lipschitz continuity of `stressElasticityOp 𝒜`. -/
theorem lipschitzWith_stressElasticityOp :
    LipschitzWith ‖stressElasticityOp 𝒜‖₊ (stressElasticityOp 𝒜) :=
  (stressElasticityOp 𝒜).lipschitzWith
end StressElasticityAPI
section EllipticCompliance
variable {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
/-- Coercivity of `stressElasticityOp 𝒜` under `IsUniformlyEllipticTensor`. -/
theorem mul_norm_sq_le_inner_stressElasticityOp (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (ω : StressSpace Ω) : m_𝒜 * ‖ω‖ ^ 2 ≤ ⟪stressElasticityOp 𝒜 ω, ω⟫_ℝ := by
  rw [stressElasticityOp_def]; exact mul_norm_sq_le_inner_applyFourthOrderTensor h𝒜 ω
/-- Strong monotonicity of `stressElasticityOp 𝒜` under `IsUniformlyEllipticTensor`. -/
theorem mul_norm_sub_sq_le_inner_stressElasticityOp (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (ω₁ ω₂ : StressSpace Ω) :
    m_𝒜 * ‖ω₁ - ω₂‖ ^ 2 ≤ ⟪stressElasticityOp 𝒜 ω₁ - stressElasticityOp 𝒜 ω₂, ω₁ - ω₂⟫_ℝ := by
  rw [← map_sub]; exact mul_norm_sq_le_inner_stressElasticityOp h𝒜 (ω₁ - ω₂)
/-- Existential coercivity witness for `stressElasticityOp 𝒜`. -/
theorem exists_pos_coercive_stressElasticityOp (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) :
    ∃ m : ℝ, 0 < m ∧ ∀ ω : StressSpace Ω, m * ‖ω‖ ^ 2 ≤ ⟪stressElasticityOp 𝒜 ω, ω⟫_ℝ :=
  ⟨m_𝒜, ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1,
    mul_norm_sq_le_inner_stressElasticityOp h𝒜⟩
/-- Lax–Milgram compliance equivalence $\widetilde{A}^{-1} : Q \simeq_L Q$. -/
def stressComplianceEquiv (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) :
    StressSpace Ω ≃L[ℝ] StressSpace Ω :=
  (coerciveLinearEquiv (exists_pos_coercive_stressElasticityOp h𝒜)).symm
theorem stressComplianceEquiv_def (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) :
    stressComplianceEquiv h𝒜 =
      (coerciveLinearEquiv (exists_pos_coercive_stressElasticityOp h𝒜)).symm := by rfl
@[simp, grind =] theorem stressComplianceEquiv_symm_apply (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (ω : StressSpace Ω) : (stressComplianceEquiv h𝒜).symm ω = stressElasticityOp 𝒜 ω := by
  rw [stressComplianceEquiv_def, ContinuousLinearEquiv.symm_symm,
    PaperLib.ContinuousMap.coerciveLinearEquiv_apply]
@[simp, grind =] theorem stressElasticityOp_stressComplianceEquiv
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (τ : StressSpace Ω) :
    stressElasticityOp 𝒜 (stressComplianceEquiv h𝒜 τ) = τ :=
  apply_coerciveLinearEquiv_symm (exists_pos_coercive_stressElasticityOp h𝒜) τ
@[simp, grind =] theorem stressComplianceEquiv_stressElasticityOp
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ω : StressSpace Ω) :
    stressComplianceEquiv h𝒜 (stressElasticityOp 𝒜 ω) = ω :=
  coerciveLinearEquiv_symm_apply_apply (exists_pos_coercive_stressElasticityOp h𝒜) ω
/-- Pointwise inverse norm bound $\|\widetilde{A}^{-1}\boldsymbol{\tau}\|_Q \le
m_{\mathcal{A}}^{-1} \|\boldsymbol{\tau}\|_Q$. -/
theorem norm_stressComplianceEquiv_apply_le (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (τ : StressSpace Ω) : ‖stressComplianceEquiv h𝒜 τ‖ ≤ m_𝒜⁻¹ * ‖τ‖ :=
  norm_coerciveLinearEquiv_symm_apply_le (exists_pos_coercive_stressElasticityOp h𝒜)
    ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1 (mul_norm_sq_le_inner_stressElasticityOp h𝒜) τ
/-- Operator norm bound $\|\widetilde{A}^{-1}\|_{\mathcal{L}(Q)} \le m_{\mathcal{A}}^{-1}$. -/
theorem norm_stressComplianceEquiv_le (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) :
    ‖(stressComplianceEquiv h𝒜 : StressSpace Ω →L[ℝ] StressSpace Ω)‖ ≤ m_𝒜⁻¹ :=
  norm_coerciveLinearEquiv_symm_le (exists_pos_coercive_stressElasticityOp h𝒜)
    ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1 (mul_norm_sq_le_inner_stressElasticityOp h𝒜)
/-- Global Lipschitz continuity of `stressComplianceEquiv h𝒜` with constant `m_𝒜⁻¹`. -/
theorem lipschitzWith_stressComplianceEquiv (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) :
    LipschitzWith (Real.toNNReal m_𝒜⁻¹) (stressComplianceEquiv h𝒜) := by
  have hm : 0 < m_𝒜 := ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
  refine LipschitzWith.of_dist_le_mul fun σ τ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hm.le), dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_stressComplianceEquiv_apply_le h𝒜 (σ - τ)
/-- Self-adjointness of $\widetilde{A}^{-1}$ on $Q$. -/
theorem inner_stressComplianceEquiv_symm (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (σ τ : StressSpace Ω) : ⟪stressComplianceEquiv h𝒜 σ, τ⟫_ℝ = ⟪σ, stressComplianceEquiv h𝒜 τ⟫_ℝ :=
  calc ⟪stressComplianceEquiv h𝒜 σ, τ⟫_ℝ
      = ⟪stressComplianceEquiv h𝒜 σ, stressElasticityOp 𝒜 (stressComplianceEquiv h𝒜 τ)⟫_ℝ := by
          rw [stressElasticityOp_stressComplianceEquiv]
    _ = ⟪stressElasticityOp 𝒜 (stressComplianceEquiv h𝒜 σ), stressComplianceEquiv h𝒜 τ⟫_ℝ :=
          (inner_stressElasticityOp_symm 𝒜 _ _).symm
    _ = ⟪σ, stressComplianceEquiv h𝒜 τ⟫_ℝ := by rw [stressElasticityOp_stressComplianceEquiv]
/-- Quantitative coercivity of $\widetilde{A}^{-1}$ on $Q$. -/
theorem le_inner_stressComplianceEquiv (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (τ : StressSpace Ω) :
    (m_𝒜 / max ‖stressElasticityOp 𝒜‖ m_𝒜 ^ 2) * ‖τ‖ ^ 2 ≤ ⟪stressComplianceEquiv h𝒜 τ, τ⟫_ℝ :=
  le_inner_coerciveLinearEquiv_symm_apply (exists_pos_coercive_stressElasticityOp h𝒜)
    ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1 (mul_norm_sq_le_inner_stressElasticityOp h𝒜) τ
/-- Quantitative strong monotonicity of $\widetilde{A}^{-1}$ on $Q$. -/
theorem le_inner_stressComplianceEquiv_sub (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (τ₁ τ₂ : StressSpace Ω) : (m_𝒜 / max ‖stressElasticityOp 𝒜‖ m_𝒜 ^ 2) * ‖τ₁ - τ₂‖ ^ 2 ≤
      ⟪stressComplianceEquiv h𝒜 τ₁ - stressComplianceEquiv h𝒜 τ₂, τ₁ - τ₂⟫_ℝ := by
  rw [← map_sub]; exact le_inner_stressComplianceEquiv h𝒜 (τ₁ - τ₂)
/-- Existential coercivity of $\widetilde{A}^{-1}$ on $Q$. -/
theorem exists_pos_coercive_stressComplianceEquiv (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) :
    ∃ m' : ℝ, 0 < m' ∧ ∀ τ : StressSpace Ω, m' * ‖τ‖ ^ 2 ≤ ⟪stressComplianceEquiv h𝒜 τ, τ⟫_ℝ :=
  PaperLib.ContinuousMap.exists_pos_coercive_coerciveLinearEquiv_symm
    (exists_pos_coercive_stressElasticityOp h𝒜)
end EllipticCompliance
/-- Joint continuity of the viscoelastic Volterra convolution kernel. -/
theorem continuous_relaxationKernel (hT : 0 ≤ T)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) :
    Continuous fun p : Icc (0 : ℝ) T × ℝ × StressSpace Ω ↦
      applyFourthOrderTensor (ℬ (projIcc 0 T hT ((p.1 : ℝ) - p.2.1))) p.2.2 :=
  (applyFourthOrderTensor (d := d) (Ω := Ω)).isBoundedBilinearMap.continuous.comp
    (by fun_prop : Continuous fun p : Icc (0 : ℝ) T × ℝ × StressSpace Ω ↦
      (ℬ (projIcc 0 T hT ((p.1 : ℝ) - p.2.1)), p.2.2))
private lemma lipschitzWith_relaxationKernel (hT : 0 ≤ T)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) (t : Icc (0 : ℝ) T) (s : ℝ) :
    LipschitzWith (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖₊ * ‖ℬ‖₊)
      (fun ω : StressSpace Ω ↦ applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) ω) := by
  set p := projIcc 0 T hT ((t : ℝ) - s); refine LipschitzWith.of_dist_le_mul fun ω₁ ω₂ ↦ ?_
  rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact ((applyFourthOrderTensor (ℬ p)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right ((applyFourthOrderTensor (d := d) (Ω := Ω)).le_opNorm (ℬ p))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ℬ.norm_coe_le_norm p) (norm_nonneg _)) (norm_nonneg _)))
/-- Stress-space Volterra relaxation operator $\widetilde{\mathcal{S}}$ on $C([0, T]; Q)$. -/
def stressRelaxationOp (hT : 0 ≤ T) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (ω : C(Icc (0 : ℝ) T, StressSpace Ω)) : C(Icc (0 : ℝ) T, StressSpace Ω) :=
  volterraOperator hT
    (fun t s τ ↦ applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) τ)
    (continuous_relaxationKernel hT ℬ) ω
/-- Forward constitutive map $\widetilde{A} + \widetilde{\mathcal{S}}$ on $C([0, T]; Q)$. -/
def stressConstitutiveMap (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (ω : C(Icc (0 : ℝ) T, StressSpace Ω)) : C(Icc (0 : ℝ) T, StressSpace Ω) :=
  addPointwiseCLM T (stressElasticityOp 𝒜) (stressRelaxationOp hT ℬ) ω
section StressRelaxationAPI
variable (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
  (ℬ ℬ₁ ℬ₂ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (ω : C(Icc (0 : ℝ) T, StressSpace Ω)) (t : Icc (0 : ℝ) T) (τ : StressSpace Ω)
theorem stressRelaxationOp_def : stressRelaxationOp hT ℬ ω = volterraOperator hT
    (fun s₀ s τ' ↦ applyFourthOrderTensor (ℬ (projIcc 0 T hT ((s₀ : ℝ) - s))) τ')
    (continuous_relaxationKernel hT ℬ) ω := by rfl
@[simp, grind =] theorem stressRelaxationOp_apply : stressRelaxationOp hT ℬ ω t =
    ∫ s in (0 : ℝ)..(t : ℝ),
      applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) (ω (projIcc 0 T hT s)) := by
  rw [stressRelaxationOp_def, PaperLib.ContinuousMap.volterraOperator_apply]
private lemma intervalIntegrable_relaxationIntegrand : IntervalIntegrable (fun s : ℝ ↦
    applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) (ω (projIcc 0 T hT s)))
    volume 0 (t : ℝ) := ((continuous_relaxationKernel hT ℬ).comp
    (by fun_prop : Continuous fun s : ℝ ↦ (t, s, ω (projIcc 0 T hT s)))).intervalIntegrable 0 t
/-- Time interval-integral representation of $(\widetilde{\mathcal{S}}\boldsymbol{\omega}(t),
\boldsymbol{\tau})_Q$. -/
theorem inner_stressRelaxationOp_eq_intervalIntegral : ⟪stressRelaxationOp hT ℬ ω t, τ⟫_ℝ =
    ∫ s in (0 : ℝ)..(t : ℝ),
      ⟪applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) (ω (projIcc 0 T hT s)), τ⟫_ℝ := by
  rw [stressRelaxationOp_apply, real_inner_comm]
  have hcomm := (innerSL ℝ τ).intervalIntegral_comp_comm
    (intervalIntegrable_relaxationIntegrand hT ℬ ω t)
  simp only [innerSL_apply_apply] at hcomm; rw [← hcomm]
  exact intervalIntegral.integral_congr fun s _ ↦ real_inner_comm _ τ
/-- Iterated time-and-space integral representation of
$(\widetilde{\mathcal{S}}\boldsymbol{\omega}(t), \boldsymbol{\tau})_Q$. -/
theorem inner_stressRelaxationOp_eq_intervalIntegral_setIntegral :
    ⟪stressRelaxationOp hT ℬ ω t, τ⟫_ℝ =
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) (ω (projIcc 0 T hT s)) x,
          τ x⟫_ℝ := by
  rw [inner_stressRelaxationOp_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun s _ ↦ inner_stressSpace_eq_setIntegral _ τ
theorem eq_stressRelaxationOp_apply_iff (σ₀ : StressSpace Ω) :
    σ₀ = stressRelaxationOp hT ℬ ω t ↔ ∀ τ' : StressSpace Ω, ⟪σ₀, τ'⟫_ℝ = ∫ s in (0 : ℝ)..(t : ℝ),
      ⟪applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s))) (ω (projIcc 0 T hT s)), τ'⟫_ℝ := by
  refine ⟨by rintro rfl τ'; exact inner_stressRelaxationOp_eq_intervalIntegral hT ℬ ω t τ',
    fun h ↦ ?_⟩
  apply ext_inner_right ℝ; intro τ'; rw [h τ', ← inner_stressRelaxationOp_eq_intervalIntegral]
/-- Quantitative history-dependence of `stressRelaxationOp hT ℬ`. -/
theorem isHistoryDependentWith_stressRelaxationOp : IsHistoryDependentWith hT
      (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖) (stressRelaxationOp hT ℬ) := by
  rw [show stressRelaxationOp hT ℬ = volterraOperator hT
    (fun s₀ s τ' ↦ applyFourthOrderTensor (ℬ (projIcc 0 T hT ((s₀ : ℝ) - s))) τ')
    (continuous_relaxationKernel hT ℬ) from funext (stressRelaxationOp_def hT ℬ)]
  simpa only [NNReal.coe_mul, coe_nnNorm] using
    PaperLib.ContinuousMap.isHistoryDependentWith_volterraOperator hT _
      (continuous_relaxationKernel hT ℬ) fun s₀ s _ ↦ lipschitzWith_relaxationKernel hT ℬ s₀ s
/-- `stressRelaxationOp hT ℬ` is history-dependent on $C([0, T]; Q)$. -/
theorem isHistoryDependent_stressRelaxationOp :
    PaperLib.ContinuousMap.IsHistoryDependent hT (stressRelaxationOp hT ℬ) :=
  (isHistoryDependentWith_stressRelaxationOp hT ℬ).isHistoryDependent
@[simp, grind =] theorem stressRelaxationOp_zero_tensor :
    stressRelaxationOp hT (0 : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) ω = 0 :=
  ContinuousMap.ext fun _ ↦ by simp
@[simp, grind =] theorem stressRelaxationOp_zero_right : stressRelaxationOp hT ℬ 0 = 0 :=
  ContinuousMap.ext fun _ ↦ by simp
/-- Pointwise perturbation estimate for `stressRelaxationOp` in $\mathcal{B}_1 - \mathcal{B}_2$. -/
theorem norm_stressRelaxationOp_sub_left_apply_le :
    ‖stressRelaxationOp hT ℬ₁ ω t - stressRelaxationOp hT ℬ₂ ω t‖ ≤
      ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ₁ - ℬ₂‖ *
        ∫ s in (0 : ℝ)..(t : ℝ), ‖ω (projIcc 0 T hT s)‖ := by
  have hint₁ := intervalIntegrable_relaxationIntegrand hT ℬ₁ ω t
  have hint₂ := intervalIntegrable_relaxationIntegrand hT ℬ₂ ω t
  have hint_norm : IntervalIntegrable (fun s : ℝ ↦ ‖ω (projIcc 0 T hT s)‖) volume 0 (t : ℝ) :=
    (by fun_prop : Continuous fun s : ℝ ↦ ‖ω (projIcc 0 T hT s)‖).intervalIntegrable 0 t
  rw [stressRelaxationOp_apply, stressRelaxationOp_apply,
    ← intervalIntegral.integral_sub hint₁ hint₂, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
    (intervalIntegral.integral_mono_on t.2.1 (hint₁.sub hint₂).norm
      (hint_norm.const_mul _) fun s _ ↦ ?_)
  set p := projIcc 0 T hT ((t : ℝ) - s); set q := projIcc 0 T hT s
  have hsub : applyFourthOrderTensor (ℬ₁ p) (ω q) - applyFourthOrderTensor (ℬ₂ p) (ω q) =
      applyFourthOrderTensor ((ℬ₁ - ℬ₂) p) (ω q) := by
    change _ = applyFourthOrderTensor (ℬ₁ p - ℬ₂ p) (ω q); rw [map_sub, sub_apply]
  rw [hsub]; exact ((applyFourthOrderTensor _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right ((applyFourthOrderTensor (d := d) (Ω := Ω)).le_opNorm _)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((ℬ₁ - ℬ₂).norm_coe_le_norm p) (norm_nonneg _)) (norm_nonneg _)))
/-- Uniform perturbation bound for `stressRelaxationOp` in $\mathcal{B}_1 - \mathcal{B}_2$. -/
theorem norm_stressRelaxationOp_sub_left_le :
    ‖stressRelaxationOp hT ℬ₁ ω - stressRelaxationOp hT ℬ₂ ω‖ ≤
      ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ₁ - ℬ₂‖ * ‖ω‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s₀ ↦ ?_
  have hint_norm : IntervalIntegrable (fun s : ℝ ↦ ‖ω (projIcc 0 T hT s)‖) volume 0 (s₀ : ℝ) :=
    (by fun_prop : Continuous fun s : ℝ ↦ ‖ω (projIcc 0 T hT s)‖).intervalIntegrable 0 s₀
  have hint_le : ∫ s in (0 : ℝ)..(s₀ : ℝ), ‖ω (projIcc 0 T hT s)‖ ≤ T * ‖ω‖ :=
    (intervalIntegral.integral_mono_on s₀.2.1 hint_norm intervalIntegrable_const
      fun s _ ↦ ω.norm_coe_le_norm (projIcc 0 T hT s)).trans <| by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right s₀.2.2 (norm_nonneg ω)
  exact ((norm_stressRelaxationOp_sub_left_apply_le hT ℬ₁ ℬ₂ ω s₀).trans
    (mul_le_mul_of_nonneg_left hint_le (by positivity))).trans_eq (by ring)
theorem stressConstitutiveMap_def : stressConstitutiveMap hT 𝒜 ℬ ω =
    addPointwiseCLM T (stressElasticityOp 𝒜) (stressRelaxationOp hT ℬ) ω := by rfl
@[simp, grind =] theorem stressConstitutiveMap_apply : stressConstitutiveMap hT 𝒜 ℬ ω t =
    stressElasticityOp 𝒜 (ω t) + stressRelaxationOp hT ℬ ω t := by
  rw [stressConstitutiveMap_def, PaperLib.ContinuousMap.addPointwiseCLM_apply]
/-- Continuity of `stressConstitutiveMap hT 𝒜 ℬ` on $C([0, T]; Q)$. -/
theorem continuous_stressConstitutiveMap : Continuous (stressConstitutiveMap hT 𝒜 ℬ) :=
  PaperLib.ContinuousMap.continuous_addPointwiseCLM (stressElasticityOp 𝒜)
    (isHistoryDependent_stressRelaxationOp hT ℬ)
end StressRelaxationAPI
/-- Sofonea–Migórski relaxation resolvent $\widetilde{\mathcal{R}}$ on $C([0, T]; Q)$. -/
def stressRelaxationResolvent (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) :
    C(Icc (0 : ℝ) T, StressSpace Ω) → C(Icc (0 : ℝ) T, StressSpace Ω) :=
  PaperLib.ContinuousMap.historyDependentResolvent (exists_pos_coercive_stressElasticityOp h𝒜)
    (isHistoryDependent_stressRelaxationOp hT ℬ)
/-- Inverse constitutive map $\widetilde{A}^{-1} + \widetilde{\mathcal{R}}$ on $C([0, T]; Q)$. -/
def stressInverseConstitutiveMap (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (σ : C(Icc (0 : ℝ) T, StressSpace Ω)) : C(Icc (0 : ℝ) T, StressSpace Ω) :=
  addPointwiseCLM T (stressComplianceEquiv h𝒜).toContinuousLinearMap
    (stressRelaxationResolvent hT h𝒜 ℬ) σ
/-- Constitutive homeomorphism $C([0, T]; Q) \simeq_t C([0, T]; Q)$. -/
def stressConstitutiveHomeomorph (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) :
    C(Icc (0 : ℝ) T, StressSpace Ω) ≃ₜ C(Icc (0 : ℝ) T, StressSpace Ω) :=
  PaperLib.ContinuousMap.addPointwiseHomeomorph (exists_pos_coercive_stressElasticityOp h𝒜)
    (isHistoryDependent_stressRelaxationOp hT ℬ)
section ResolventAPI
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (σ ω : C(Icc (0 : ℝ) T, StressSpace Ω)) (t : Icc (0 : ℝ) T)
theorem stressRelaxationResolvent_def : stressRelaxationResolvent hT h𝒜 ℬ =
    PaperLib.ContinuousMap.historyDependentResolvent (exists_pos_coercive_stressElasticityOp h𝒜)
      (isHistoryDependent_stressRelaxationOp hT ℬ) := by rfl
/-- `stressRelaxationResolvent hT h𝒜 ℬ` is history-dependent on $C([0, T]; Q)$. -/
theorem isHistoryDependent_stressRelaxationResolvent :
    PaperLib.ContinuousMap.IsHistoryDependent hT (stressRelaxationResolvent hT h𝒜 ℬ) :=
  PaperLib.ContinuousMap.isHistoryDependent_historyDependentResolvent
    (exists_pos_coercive_stressElasticityOp h𝒜) (isHistoryDependent_stressRelaxationOp hT ℬ)
theorem stressInverseConstitutiveMap_def : stressInverseConstitutiveMap hT h𝒜 ℬ σ =
    addPointwiseCLM T (stressComplianceEquiv h𝒜).toContinuousLinearMap
      (stressRelaxationResolvent hT h𝒜 ℬ) σ := by rfl
@[simp, grind =] theorem stressInverseConstitutiveMap_apply :
    stressInverseConstitutiveMap hT h𝒜 ℬ σ t =
      stressComplianceEquiv h𝒜 (σ t) + stressRelaxationResolvent hT h𝒜 ℬ σ t := by
  rw [stressInverseConstitutiveMap_def, PaperLib.ContinuousMap.addPointwiseCLM_apply]; rfl
@[simp, grind =] theorem stressConstitutiveMap_stressInverseConstitutiveMap :
    stressConstitutiveMap hT 𝒜 ℬ (stressInverseConstitutiveMap hT h𝒜 ℬ σ) = σ :=
  PaperLib.ContinuousMap.addPointwiseCLM_apply_historyDependentResolvent
    (exists_pos_coercive_stressElasticityOp h𝒜) (isHistoryDependent_stressRelaxationOp hT ℬ) σ
@[simp, grind =] theorem stressInverseConstitutiveMap_stressConstitutiveMap :
    stressInverseConstitutiveMap hT h𝒜 ℬ (stressConstitutiveMap hT 𝒜 ℬ ω) = ω :=
  PaperLib.ContinuousMap.addPointwiseCLM_historyDependentResolvent_apply
    (exists_pos_coercive_stressElasticityOp h𝒜) (isHistoryDependent_stressRelaxationOp hT ℬ) ω
@[simp, grind =] theorem stressRelaxationResolvent_zero_tensor :
    stressRelaxationResolvent hT h𝒜 (0 : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) σ = 0 := by
  refine ContinuousMap.ext fun s ↦ ?_
  have h1 := DFunLike.congr_fun (stressConstitutiveMap_stressInverseConstitutiveMap hT h𝒜 0 σ) s
  simp only [stressConstitutiveMap_apply, stressInverseConstitutiveMap_apply,
    stressRelaxationOp_zero_tensor, ContinuousMap.zero_apply, add_zero, map_add,
    stressElasticityOp_stressComplianceEquiv] at h1
  simpa using congrArg (stressComplianceEquiv h𝒜) (add_left_cancel (h1.trans (add_zero (σ s)).symm))
/-- Quantitative history-dependence estimate for `stressRelaxationResolvent hT h𝒜 ℬ`. -/
theorem isHistoryDependentWith_stressRelaxationResolvent : IsHistoryDependentWith hT
      ((‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖) / m_𝒜 ^ 2 *
        Real.exp ((‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖) * T / m_𝒜))
      (stressRelaxationResolvent hT h𝒜 ℬ) := by
  set L := ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖; rcases lt_or_ge 0 L with hL_pos | hL_le
  · exact PaperLib.ContinuousMap.isHistoryDependentWith_historyDependentResolvent
      (exists_pos_coercive_stressElasticityOp h𝒜) (isHistoryDependent_stressRelaxationOp hT ℬ)
      ((isUniformlyEllipticTensor_iff m_𝒜 𝒜).mp h𝒜).1
      (mul_norm_sq_le_inner_stressElasticityOp h𝒜) hL_pos
      (isHistoryDependentWith_stressRelaxationOp hT ℬ)
  · have hL0 : L = 0 := le_antisymm hL_le (by positivity); rw [hL0, zero_div, zero_mul]
    have hS0 : ∀ ω' : C(Icc (0 : ℝ) T, StressSpace Ω), stressRelaxationOp hT ℬ ω' = 0 := fun ω' ↦ by
      have hhd := (PaperLib.ContinuousMap.isHistoryDependentWith_iff hT L _).mp
        (isHistoryDependentWith_stressRelaxationOp hT ℬ) ω' 0
      refine ContinuousMap.ext fun s ↦ norm_le_zero_iff.mp ?_; have hs := hhd s
      rwa [hL0, zero_mul, stressRelaxationOp_zero_right, ContinuousMap.zero_apply, sub_zero] at hs
    have hR0 : stressRelaxationResolvent hT h𝒜 ℬ = 0 := by
      funext σ'; refine ContinuousMap.ext fun s ↦ ?_
      have h1 := DFunLike.congr_fun
        (stressConstitutiveMap_stressInverseConstitutiveMap hT h𝒜 ℬ σ') s
      rw [stressConstitutiveMap_apply, hS0, ContinuousMap.zero_apply, add_zero,
        stressInverseConstitutiveMap_apply, map_add, stressElasticityOp_stressComplianceEquiv] at h1
      simpa using congrArg (stressComplianceEquiv h𝒜)
        (add_left_cancel (h1.trans (add_zero (σ' s)).symm))
    rw [hR0]; exact PaperLib.ContinuousMap.isHistoryDependentWith_zero hT le_rfl
@[simp, grind =] theorem stressConstitutiveHomeomorph_apply :
    stressConstitutiveHomeomorph hT h𝒜 ℬ ω = stressConstitutiveMap hT 𝒜 ℬ ω := by
  rw [stressConstitutiveHomeomorph, PaperLib.ContinuousMap.addPointwiseHomeomorph_apply,
    stressConstitutiveMap_def]
@[simp, grind =] theorem stressConstitutiveHomeomorph_symm_apply :
    (stressConstitutiveHomeomorph hT h𝒜 ℬ).symm σ = stressInverseConstitutiveMap hT h𝒜 ℬ σ := by
  rw [stressConstitutiveHomeomorph, PaperLib.ContinuousMap.addPointwiseHomeomorph_symm_apply,
    stressInverseConstitutiveMap_def, stressComplianceEquiv_def, stressRelaxationResolvent_def]
/-- Pointwise constitutive inversion equivalence on $C([0, T]; Q)$. -/
theorem forall_eq_stressConstitutiveMap_iff_forall_eq_stressInverseConstitutiveMap :
    (∀ s : Icc (0 : ℝ) T, σ s = stressElasticityOp 𝒜 (ω s) + stressRelaxationOp hT ℬ ω s) ↔
      ∀ s : Icc (0 : ℝ) T,
        ω s = stressComplianceEquiv h𝒜 (σ s) + stressRelaxationResolvent hT h𝒜 ℬ σ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hσ : σ = stressConstitutiveMap hT 𝒜 ℬ ω :=
      ContinuousMap.ext fun s ↦ (h s).trans (stressConstitutiveMap_apply hT 𝒜 ℬ ω s).symm
    intro s; rw [hσ, ← stressInverseConstitutiveMap_apply,
      stressInverseConstitutiveMap_stressConstitutiveMap]
  · have hω : ω = stressInverseConstitutiveMap hT h𝒜 ℬ σ :=
      ContinuousMap.ext fun s ↦ (h s).trans (stressInverseConstitutiveMap_apply hT h𝒜 ℬ σ s).symm
    intro s; rw [hω, ← stressConstitutiveMap_apply,
      stressConstitutiveMap_stressInverseConstitutiveMap]
end ResolventAPI
end StressOperators
section DisplacementOperators
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {T : ℝ}
/-- Displacement-space elasticity operator $A = G \circ \widetilde{A} \circ
\boldsymbol{\varepsilon} : V \to V$. -/
def displacementElasticityOp (𝒜 : FourthOrderTensorSpace d Ω) :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ]
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  strainLeftInverseOp.comp ((stressElasticityOp 𝒜).comp strainOp)
/-- Displacement-space Volterra relaxation operator $\mathcal{S}$ on $C([0, T]; V)$. -/
def displacementRelaxationOp (hT : 0 ≤ T) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
  strainLeftInverseTrajectory (stressRelaxationOp hT ℬ (strainTrajectory u))
section DisplacementOperatorsAPI
variable (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
  (ℬ ℬ₁ ℬ₂ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (t : Icc (0 : ℝ) T) (w₁ w₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
theorem displacementElasticityOp_def : (displacementElasticityOp 𝒜 :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) =
    strainLeftInverseOp.comp ((stressElasticityOp 𝒜).comp strainOp) := by rfl
theorem displacementElasticityOp_apply :
    displacementElasticityOp 𝒜 w₁ = strainLeftInverseOp (stressElasticityOp 𝒜 (strainOp w₁)) := by
  rfl
@[simp, grind =] theorem displacementElasticityOp_zero_tensor :
    (displacementElasticityOp (0 : FourthOrderTensorSpace d Ω) :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) = 0 := by
  ext w; simp [displacementElasticityOp_apply]
/-- Inner-product bridge $(A\mathbf{u}, \mathbf{v})_V =
(\widetilde{A}\boldsymbol{\varepsilon}(\mathbf{u}), \boldsymbol{\varepsilon}(\mathbf{v}))_Q$. -/
theorem inner_displacementElasticityOp_eq_inner_stress :
    ⟪displacementElasticityOp 𝒜 w₁, w₂⟫_ℝ = ⟪stressElasticityOp 𝒜 (strainOp w₁), strainOp w₂⟫_ℝ :=
  inner_strainLeftInverseOp_eq_inner_strainOp (stressElasticityOp 𝒜 (strainOp w₁)) w₂
/-- Set-integral representation of $(A\mathbf{u}, \mathbf{v})_V$ over $\Omega$. -/
theorem inner_displacementElasticityOp_eq_setIntegral :
    ⟪displacementElasticityOp 𝒜 w₁, w₂⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪applyFourthOrderTensor 𝒜 (strainOp w₁) x, strainOp w₂ x⟫_ℝ :=
  (inner_displacementElasticityOp_eq_inner_stress 𝒜 w₁ w₂).trans
    (inner_stressElasticityOp_eq_setIntegral 𝒜 (strainOp w₁) (strainOp w₂))
theorem eq_displacementElasticityOp_iff : w₁ = displacementElasticityOp 𝒜 w₂ ↔
    ∀ v' : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos, ⟪w₁, v'⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪applyFourthOrderTensor 𝒜 (strainOp w₂) x, strainOp v' x⟫_ℝ := by
  refine ⟨by rintro rfl v'; exact inner_displacementElasticityOp_eq_setIntegral 𝒜 w₂ v', fun h ↦ ?_⟩
  apply ext_inner_right ℝ; intro v'; rw [h v', ← inner_displacementElasticityOp_eq_setIntegral]
/-- Self-adjointness of `displacementElasticityOp 𝒜` on $V$. -/
theorem inner_displacementElasticityOp_symm :
    ⟪displacementElasticityOp 𝒜 w₁, w₂⟫_ℝ = ⟪w₁, displacementElasticityOp 𝒜 w₂⟫_ℝ := by
  calc ⟪displacementElasticityOp 𝒜 w₁, w₂⟫_ℝ
      = ⟪stressElasticityOp 𝒜 (strainOp w₁), strainOp w₂⟫_ℝ :=
        inner_displacementElasticityOp_eq_inner_stress 𝒜 w₁ w₂
    _ = ⟪strainOp w₁, stressElasticityOp 𝒜 (strainOp w₂)⟫_ℝ := inner_stressElasticityOp_symm 𝒜 _ _
    _ = ⟪stressElasticityOp 𝒜 (strainOp w₂), strainOp w₁⟫_ℝ := real_inner_comm _ _
    _ = ⟪displacementElasticityOp 𝒜 w₂, w₁⟫_ℝ :=
        (inner_displacementElasticityOp_eq_inner_stress 𝒜 w₂ w₁).symm
    _ = ⟪w₁, displacementElasticityOp 𝒜 w₂⟫_ℝ := real_inner_comm _ _
/-- Operator norm bound $\|A\|_{\mathcal{L}(V)} \le \|\widetilde{A}\|_{\mathcal{L}(Q)}$. -/
theorem norm_displacementElasticityOp_le : ‖(displacementElasticityOp 𝒜 :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ ≤
    ‖stressElasticityOp 𝒜‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (stressElasticityOp 𝒜)) fun w ↦ ?_
  rw [displacementElasticityOp_apply]
  exact ((norm_strainLeftInverseOp_le hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos _).trans
    ((stressElasticityOp 𝒜).le_opNorm _)).trans_eq (by rw [norm_strainOp])
/-- Global Lipschitz continuity of `displacementElasticityOp 𝒜` on $V$. -/
theorem lipschitzWith_displacementElasticityOp : LipschitzWith ‖(displacementElasticityOp 𝒜 :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖₊
    (displacementElasticityOp 𝒜 :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _) :=
  (displacementElasticityOp 𝒜).lipschitzWith
theorem displacementRelaxationOp_def : displacementRelaxationOp hT ℬ u =
    strainLeftInverseTrajectory (stressRelaxationOp hT ℬ (strainTrajectory u)) := by rfl
@[simp, grind =] theorem displacementRelaxationOp_apply : displacementRelaxationOp hT ℬ u t =
    strainLeftInverseOp (stressRelaxationOp hT ℬ (strainTrajectory u) t) := by rfl
/-- Inner-product bridge $(\mathcal{S}\mathbf{u}(t), \mathbf{v})_V =
(\widetilde{\mathcal{S}}(\boldsymbol{\varepsilon}(\mathbf{u}))(t),
\boldsymbol{\varepsilon}(\mathbf{v}))_Q$. -/
theorem inner_displacementRelaxationOp_eq_inner_stress : ⟪displacementRelaxationOp hT ℬ u t, w₁⟫_ℝ =
    ⟪stressRelaxationOp hT ℬ (strainTrajectory u) t, strainOp w₁⟫_ℝ :=
  inner_strainLeftInverseOp_eq_inner_strainOp _ w₁
/-- Time interval-integral representation of $(\mathcal{S}\mathbf{u}(t), \mathbf{v})_V$. -/
theorem inner_displacementRelaxationOp_eq_intervalIntegral :
    ⟪displacementRelaxationOp hT ℬ u t, w₁⟫_ℝ = ∫ s in (0 : ℝ)..(t : ℝ),
      ⟪applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s)))
        (strainOp (u (projIcc 0 T hT s))), strainOp w₁⟫_ℝ :=
  (inner_displacementRelaxationOp_eq_inner_stress hT ℬ u t w₁).trans
    (inner_stressRelaxationOp_eq_intervalIntegral hT ℬ (strainTrajectory u) t (strainOp w₁))
/-- Iterated integral representation of $(\mathcal{S}\mathbf{u}(t), \mathbf{v})_V$. -/
theorem inner_displacementRelaxationOp_eq_intervalIntegral_setIntegral :
    ⟪displacementRelaxationOp hT ℬ u t, w₁⟫_ℝ =
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s)))
          (strainOp (u (projIcc 0 T hT s))) x, strainOp w₁ x⟫_ℝ :=
  (inner_displacementRelaxationOp_eq_inner_stress hT ℬ u t w₁).trans
    (inner_stressRelaxationOp_eq_intervalIntegral_setIntegral hT ℬ (strainTrajectory u) t
      (strainOp w₁))
theorem eq_displacementRelaxationOp_apply_iff : w₁ = displacementRelaxationOp hT ℬ u t ↔
    ∀ v' : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos, ⟪w₁, v'⟫_ℝ =
      ∫ s in (0 : ℝ)..(t : ℝ), ⟪applyFourthOrderTensor (ℬ (projIcc 0 T hT ((t : ℝ) - s)))
        (strainOp (u (projIcc 0 T hT s))), strainOp v'⟫_ℝ := by
  refine ⟨by rintro rfl v'; exact inner_displacementRelaxationOp_eq_intervalIntegral hT ℬ u t v',
    fun h ↦ ?_⟩
  apply ext_inner_right ℝ; intro v'; rw [h v', ← inner_displacementRelaxationOp_eq_intervalIntegral]
/-- Quantitative history-dependence of `displacementRelaxationOp hT ℬ`. -/
theorem isHistoryDependentWith_displacementRelaxationOp :
    IsHistoryDependentWith hT (‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ‖)
      (displacementRelaxationOp hT ℬ :
        C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) → _) := by
  rw [PaperLib.ContinuousMap.isHistoryDependentWith_iff]; intro u₁ u₂ s₀
  have hstress := (PaperLib.ContinuousMap.isHistoryDependentWith_iff hT _ _).mp
    (isHistoryDependentWith_stressRelaxationOp hT ℬ) (strainTrajectory u₁) (strainTrajectory u₂) s₀
  refine ((?_ : ‖displacementRelaxationOp hT ℬ u₁ s₀ - displacementRelaxationOp hT ℬ u₂ s₀‖ ≤
      ‖stressRelaxationOp hT ℬ (strainTrajectory u₁) s₀ -
        stressRelaxationOp hT ℬ (strainTrajectory u₂) s₀‖).trans hstress).trans_eq ?_
  · rw [displacementRelaxationOp_apply, displacementRelaxationOp_apply, ← map_sub]
    exact norm_strainLeftInverseOp_le hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos _
  · congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [strainTrajectory_apply, strainTrajectory_apply, ← map_sub, norm_strainOp]
/-- `displacementRelaxationOp hT ℬ` is history-dependent on $C([0, T]; V)$. -/
theorem isHistoryDependent_displacementRelaxationOp :
    PaperLib.ContinuousMap.IsHistoryDependent hT (displacementRelaxationOp hT ℬ :
      C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) → _) :=
  (isHistoryDependentWith_displacementRelaxationOp hT ℬ).isHistoryDependent
@[simp, grind =] theorem displacementRelaxationOp_zero_tensor :
    displacementRelaxationOp hT (0 : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) u = 0 := by
  rw [displacementRelaxationOp_def, stressRelaxationOp_zero_tensor,
    strainLeftInverseTrajectory_zero]
@[simp, grind =] theorem displacementRelaxationOp_zero_right : (displacementRelaxationOp hT ℬ 0 :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) = 0 := by
  rw [displacementRelaxationOp_def, strainTrajectory_zero, stressRelaxationOp_zero_right,
    strainLeftInverseTrajectory_zero]
/-- Pointwise bound for `displacementRelaxationOp` in $\mathcal{B}_1 - \mathcal{B}_2$. -/
theorem norm_displacementRelaxationOp_sub_left_apply_le :
    ‖displacementRelaxationOp hT ℬ₁ u t - displacementRelaxationOp hT ℬ₂ u t‖ ≤
      ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * ‖ℬ₁ - ℬ₂‖ *
        ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s)‖ := by
  refine ((?_ : ‖displacementRelaxationOp hT ℬ₁ u t - displacementRelaxationOp hT ℬ₂ u t‖ ≤
      ‖stressRelaxationOp hT ℬ₁ (strainTrajectory u) t -
        stressRelaxationOp hT ℬ₂ (strainTrajectory u) t‖).trans
    (norm_stressRelaxationOp_sub_left_apply_le hT ℬ₁ ℬ₂ (strainTrajectory u) t)).trans_eq ?_
  · rw [displacementRelaxationOp_apply, displacementRelaxationOp_apply, ← map_sub]
    exact norm_strainLeftInverseOp_le hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos _
  · congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [strainTrajectory_apply, norm_strainOp]
/-- Uniform bound for `displacementRelaxationOp` in $\mathcal{B}_1 - \mathcal{B}_2$. -/
theorem norm_displacementRelaxationOp_sub_left_le :
    ‖displacementRelaxationOp hT ℬ₁ u - displacementRelaxationOp hT ℬ₂ u‖ ≤
      ‖applyFourthOrderTensor (d := d) (Ω := Ω)‖ * T * ‖ℬ₁ - ℬ₂‖ * ‖u‖ := by
  rw [displacementRelaxationOp_def, displacementRelaxationOp_def, ← strainLeftInverseTrajectory_sub]
  refine (norm_strainLeftInverseTrajectory_le _).trans ?_
  simpa only [norm_strainTrajectory] using
    norm_stressRelaxationOp_sub_left_le hT ℬ₁ ℬ₂ (strainTrajectory u)
/-- Constitutive inner-product identity between displacement and stress operators. -/
theorem inner_displacementElasticityOp_add_displacementRelaxationOp :
    ⟪displacementElasticityOp 𝒜 (u t), w₁⟫_ℝ + ⟪displacementRelaxationOp hT ℬ u t, w₁⟫_ℝ =
      ⟪stressElasticityOp 𝒜 (strainOp (u t)) +
        stressRelaxationOp hT ℬ (strainTrajectory u) t, strainOp w₁⟫_ℝ := by
  rw [inner_displacementElasticityOp_eq_inner_stress,
    inner_displacementRelaxationOp_eq_inner_stress, inner_add_left]
/-- Equivalence between operator and Volterra-integral forms of the constitutive law. -/
theorem forall_stress_eq_constitutive_strain_iff_integral (σ : C(Icc (0 : ℝ) T, StressSpace Ω)) :
    (∀ s : Icc (0 : ℝ) T, σ s = stressElasticityOp 𝒜 (strainOp (u s)) +
        stressRelaxationOp hT ℬ (strainTrajectory u) s) ↔
      ∀ s : Icc (0 : ℝ) T, σ s = applyFourthOrderTensor 𝒜 (strainOp (u s)) +
        ∫ r in (0 : ℝ)..(s : ℝ), applyFourthOrderTensor (ℬ (projIcc 0 T hT ((s : ℝ) - r)))
          (strainOp (u (projIcc 0 T hT r))) := by
  simp only [stressElasticityOp_def, stressRelaxationOp_apply, strainTrajectory_apply]
end DisplacementOperatorsAPI
/-- Coercivity of `displacementElasticityOp 𝒜` under `IsUniformlyEllipticTensor`. -/
theorem mul_norm_sq_le_inner_displacementElasticityOp {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    m_𝒜 * ‖u‖ ^ 2 ≤ ⟪displacementElasticityOp 𝒜 u, u⟫_ℝ := by
  rw [inner_displacementElasticityOp_eq_inner_stress, ← norm_strainOp u]
  exact mul_norm_sq_le_inner_stressElasticityOp h𝒜 (strainOp u)
/-- Strong monotonicity of `displacementElasticityOp 𝒜` under `IsUniformlyEllipticTensor`. -/
theorem mul_norm_sub_sq_le_inner_displacementElasticityOp {m_𝒜 : ℝ}
    {𝒜 : FourthOrderTensorSpace d Ω} (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (u₁ u₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) : m_𝒜 * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪displacementElasticityOp 𝒜 u₁ - displacementElasticityOp 𝒜 u₂, u₁ - u₂⟫_ℝ := by
  rw [← map_sub]; exact mul_norm_sq_le_inner_displacementElasticityOp h𝒜 (u₁ - u₂)
/-- Equivalence between forward and inverse viscoelastic constitutive laws along `u`. -/
theorem forall_stress_eq_constitutive_strain_iff_inverse (hT : 0 ≤ T) {m_𝒜 : ℝ}
    {𝒜 : FourthOrderTensorSpace d Ω} (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)) (σ : C(Icc (0 : ℝ) T, StressSpace Ω))
    (u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    (∀ s : Icc (0 : ℝ) T, σ s = stressElasticityOp 𝒜 (strainOp (u s)) +
        stressRelaxationOp hT ℬ (strainTrajectory u) s) ↔ ∀ s : Icc (0 : ℝ) T,
        strainOp (u s) = stressComplianceEquiv h𝒜 (σ s) + stressRelaxationResolvent hT h𝒜 ℬ σ s :=
  forall_eq_stressConstitutiveMap_iff_forall_eq_stressInverseConstitutiveMap hT h𝒜 ℬ σ
    (strainTrajectory u)
end DisplacementOperators

/-! ### Section 3: Contact Functional $j$, Force Trajectory $\mathbf{f}$, and Sets $\Sigma(t)$ -/

section ContactFunctionalAndForces
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₂ Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
/-- Rigid-plastic contact functional $j(\mathbf{v}) = \int_{\Gamma_3} F\, v_\nu^+\,da$. -/
def contactFunctional (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) : ℝ :=
  ∫ x, F x * max (normalTraceOp Γ₃ v x) 0 ∂
    (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃
/-- Positive homogeneity $j(c\mathbf{v}) = c\, j(\mathbf{v})$ for $c \ge 0$. -/
theorem contactFunctional_smul_of_nonneg (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)) {c : ℝ} (hc : 0 ≤ c)
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    contactFunctional F (c • v) = c * contactFunctional F v := by
  rw [contactFunctional, contactFunctional, ← integral_const_mul, map_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (normalTraceOp Γ₃ v)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, ← mul_zero c, ← mul_max_of_nonneg _ 0 hc, mul_zero]; ring
section ContactFunctionalAPI
variable (F F₁ F₂ : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (u v v₁ v₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
/-- Bochner integrability of $x \mapsto F(x) \max(v_\nu(x), 0)$ on $\Gamma_3$. -/
theorem integrable_mul_posPart_normalTraceOp :
    Integrable (fun x ↦ F x * max (normalTraceOp Γ₃ v x) 0)
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃) := by
  let μ₃ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃
  have hmeas : AEStronglyMeasurable (fun x ↦ max (normalTraceOp Γ₃ v x) 0) μ₃ :=
    (Lp.aestronglyMeasurable (normalTraceOp Γ₃ v)).sup aestronglyMeasurable_const
  have hmem : MemLp (fun x ↦ max (normalTraceOp Γ₃ v x) 0) 2 μ₃ :=
    memLp_two_of_ae_abs_le hmeas (normalTraceOp Γ₃ v)
      (Eventually.of_forall fun _ ↦ abs_max_zero_le _)
  refine (L2.integrable_inner (hmem.toLp _) F).congr ?_
  filter_upwards [hmem.coeFn_toLp] with x hx; rw [RCLike.inner_apply, conj_trivial, hx]
theorem contactFunctional_def : contactFunctional F v = ∫ x, F x * max (normalTraceOp Γ₃ v x) 0 ∂
    (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃ := by rfl
@[simp, grind =] theorem contactFunctional_zero : contactFunctional F
    (0 : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) = 0 := by
  let μ₃ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃
  rw [contactFunctional_def, map_zero]; refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ₃] with x hx
  change F x * max ((0 : Lp ℝ 2 μ₃) x) 0 = 0; rw [hx, Pi.zero_apply, max_self, mul_zero]
@[simp, grind =] theorem contactFunctional_zero_yield : contactFunctional (0 : Lp ℝ 2
    ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)) v =
    0 := by
  let μ₃ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃
  rw [contactFunctional_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ₃] with x hx
  change (0 : Lp ℝ 2 μ₃) x * max (normalTraceOp Γ₃ v x) 0 = 0; rw [hx, Pi.zero_apply, zero_mul]
/-- Joint perturbation bound for `contactFunctional` in `(F, v)`. -/
theorem abs_contactFunctional_sub_left_le : |(contactFunctional F₁ v₂ - contactFunctional F₁ v₁) -
        (contactFunctional F₂ v₂ - contactFunctional F₂ v₁)| ≤
      ‖F₁ - F₂‖ * ‖boundaryTraceOp (v₂ - v₁)‖ := by
  let μ₃ := (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃
  have hi12 := integrable_mul_posPart_normalTraceOp F₁ v₂
  have hi11 := integrable_mul_posPart_normalTraceOp F₁ v₁
  have hi22 := integrable_mul_posPart_normalTraceOp F₂ v₂
  have hi21 := integrable_mul_posPart_normalTraceOp F₂ v₁; let h : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ max (normalTraceOp Γ₃ v₂ x) 0 - max (normalTraceOp Γ₃ v₁ x) 0
  have hh_meas : AEStronglyMeasurable h μ₃ :=
    ((Lp.aestronglyMeasurable (normalTraceOp Γ₃ v₂)).sup aestronglyMeasurable_const).sub
      ((Lp.aestronglyMeasurable (normalTraceOp Γ₃ v₁)).sup aestronglyMeasurable_const)
  have hh_le : ∀ᵐ x ∂μ₃, |h x| ≤ |normalTraceOp Γ₃ (v₂ - v₁) x| := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (normalTraceOp Γ₃ v₂) (normalTraceOp Γ₃ v₁)] with x hx
    rw [hx, Pi.sub_apply]; exact abs_max_zero_sub_max_zero_le _ _
  have hh_mem : MemLp h 2 μ₃ := memLp_two_of_ae_abs_le hh_meas (normalTraceOp Γ₃ (v₂ - v₁)) hh_le
  have hd₁ : Integrable (fun x ↦ F₁ x * max (normalTraceOp Γ₃ v₂ x) 0 -
      F₁ x * max (normalTraceOp Γ₃ v₁ x) 0) μ₃ := hi12.sub hi11
  have hd₂ : Integrable (fun x ↦ F₂ x * max (normalTraceOp Γ₃ v₂ x) 0 -
      F₂ x * max (normalTraceOp Γ₃ v₁ x) 0) μ₃ := hi22.sub hi21
  have heq : (contactFunctional F₁ v₂ - contactFunctional F₁ v₁) -
      (contactFunctional F₂ v₂ - contactFunctional F₂ v₁) = ⟪hh_mem.toLp h, F₁ - F₂⟫_ℝ := by
    simp only [contactFunctional_def]
    rw [← integral_sub hi12 hi11, ← integral_sub hi22 hi21, ← integral_sub hd₁ hd₂, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh_mem.coeFn_toLp, Lp.coeFn_sub F₁ F₂] with x hhx hFx
    rw [RCLike.inner_apply, conj_trivial, hhx, hFx, Pi.sub_apply]; dsimp only [h]; ring
  rw [heq]; exact (((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_left
      (norm_toLp_two_le_of_ae_abs_le hh_mem (normalTraceOp Γ₃ (v₂ - v₁)) hh_le)
      (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (norm_normalTraceOp_le_boundaryTraceOp Γ₃ (v₂ - v₁)) (norm_nonneg _))
/-- Boundary-trace Lipschitz bound for `contactFunctional F`. -/
theorem abs_contactFunctional_sub_le :
    |contactFunctional F u - contactFunctional F v| ≤ ‖F‖ * ‖boundaryTraceOp (u - v)‖ := by
  simpa using abs_contactFunctional_sub_left_le F 0 v u
/-- Global Lipschitz continuity of `contactFunctional F` on $V$. -/
theorem lipschitzWith_contactFunctional : LipschitzWith (‖F‖₊ * ‖(boundaryTraceOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖₊)
    (contactFunctional F : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.dist_eq, dist_eq_norm]
  exact ((abs_contactFunctional_sub_le F y z).trans
    (mul_le_mul_of_nonneg_left (boundaryTraceOp.le_opNorm (y - z)) (norm_nonneg F))).trans_eq
    (mul_assoc _ _ _).symm
/-- Continuity of `contactFunctional F` on $V$. -/
theorem continuous_contactFunctional : Continuous (contactFunctional F :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos → ℝ) :=
  (lipschitzWith_contactFunctional F).continuous
/-- Lower semicontinuity of `contactFunctional F` on $V$. -/
theorem lowerSemicontinuous_contactFunctional : LowerSemicontinuous (contactFunctional F :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos → ℝ) :=
  (continuous_contactFunctional F).lowerSemicontinuous
end ContactFunctionalAPI
section ConvexContactFunctional
variable {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
/-- Nonnegativity of `contactFunctional F v` under $F \ge 0$ a.e. on $\Gamma_3$. -/
theorem contactFunctional_nonneg (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    0 ≤ contactFunctional F v := by
  rw [contactFunctional_def]
  exact integral_nonneg_of_ae (hF.mono fun _ hx ↦ mul_nonneg hx (le_max_right _ 0))
/-- Subadditivity of `contactFunctional F` under $F \ge 0$ a.e. on $\Gamma_3$. -/
theorem contactFunctional_add_le (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (u v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    contactFunctional F (u + v) ≤ contactFunctional F u + contactFunctional F v := by
  simp only [contactFunctional_def]; rw [← integral_add (integrable_mul_posPart_normalTraceOp F u)
    (integrable_mul_posPart_normalTraceOp F v)]
  refine integral_mono_ae (integrable_mul_posPart_normalTraceOp F (u + v))
    ((integrable_mul_posPart_normalTraceOp F u).add (integrable_mul_posPart_normalTraceOp F v)) ?_
  rw [map_add]
  filter_upwards [hF, Lp.coeFn_add (normalTraceOp Γ₃ u) (normalTraceOp Γ₃ v)] with x hFx hadd
  rw [hadd, Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (max_add_zero_le _ _) hFx).trans_eq (mul_add _ _ _)
/-- Global convexity of `contactFunctional F` on $V$ under $F \ge 0$ a.e. on $\Gamma_3$. -/
theorem convexOn_contactFunctional (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F) : ConvexOn ℝ Set.univ
    (contactFunctional F : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩; simp only [smul_eq_mul]
  exact (contactFunctional_add_le hF (a • u) (b • v)).trans_eq <| by
    rw [contactFunctional_smul_of_nonneg F ha, contactFunctional_smul_of_nonneg F hb]
/-- Convex subdifferentiability of `contactFunctional F` under $F \ge 0$ a.e. on $\Gamma_3$. -/
theorem exists_subgradient_contactFunctional (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (u : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :
    ∃ ξ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
        ⟪ξ, v - u⟫_ℝ ≤ contactFunctional F v - contactFunctional F u := by
  let K := ‖F‖₊ *
    ‖(boundaryTraceOp : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖₊
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt
      (contactFunctional F : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos → ℝ) u :=
    VariationalAnalysis.isLocallyLipschitzAt_iff.mpr ⟨(K : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
        ⟨K.coe_nonneg, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
          have hd := (lipschitzWith_contactFunctional F).dist_le_mul y z
          rwa [Real.dist_eq, dist_eq_norm] at hd⟩⟩
  obtain ⟨ξ, hξ⟩ := hlip.nonempty_clarkeGradSubdiff
  rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
    (convexOn_contactFunctional hF) (continuous_contactFunctional F).continuousAt] at hξ
  exact ⟨ξ, fun v ↦ by linarith [hξ v]⟩
end ConvexContactFunctional
/-- Riesz representative $\mathbf{f} \in V$ of forces $(\mathbf{f}_0, \mathbf{f}_2)$. -/
def forceVector
    (f₀ : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (f₂ : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂))) :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos :=
  (InnerProductSpace.toDual ℝ (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)).symm
    ((innerSL ℝ f₀).comp displacementValueOp + (innerSL ℝ f₂).comp (partialTraceOp Γ₂))
section ForceVectorAPI
variable
  (f₀ g₀ : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
  (f₂ g₂ : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
    ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂)))
  (v w : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
theorem forceVector_def :
    (forceVector f₀ f₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) =
      (InnerProductSpace.toDual ℝ
        (ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)).symm
        ((innerSL ℝ f₀).comp displacementValueOp + (innerSL ℝ f₂).comp (partialTraceOp Γ₂)) := by
  rfl
/-- Riesz inner-product identity for `forceVector f₀ f₂` on $V$. -/
@[grind =] theorem inner_forceVector_eq :
    ⟪(forceVector f₀ f₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos), v⟫_ℝ =
      ⟪f₀, displacementValueOp v⟫_ℝ + ⟪f₂, partialTraceOp Γ₂ v⟫_ℝ := by
  change InnerProductSpace.toDual ℝ _ (forceVector f₀ f₂) v = _
  rw [forceVector_def, LinearIsometryEquiv.apply_symm_apply]; rfl
/-- Explicit integral representation of `⟪forceVector f₀ f₂, v⟫_ℝ` over $\Omega$ and $\Gamma_2$. -/
theorem inner_forceVector_eq_setIntegral :
    ⟪(forceVector f₀ f₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos), v⟫_ℝ =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, f₀ i x * displacementValueOp v i x) +
      ∫ x, (∑ i : Fin d, f₂ i x * partialTraceOp Γ₂ v i x) ∂
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂ := by
  have hsum {μ : Measure (EuclideanSpace ℝ (Fin d))}
      (a b : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 μ)) :
      ⟪a, b⟫_ℝ = ∫ x, (∑ i : Fin d, a i x * b i x) ∂μ := by
    have hint (i : Fin d) : Integrable (fun x ↦ a i x * b i x) μ :=
      (L2.integrable_inner (b i) (a i)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial])
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [inner_forceVector_eq, hsum f₀ (displacementValueOp v), hsum f₂ (partialTraceOp Γ₂ v)]
theorem eq_forceVector_iff : w = forceVector f₀ f₂ ↔
    ∀ v' : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ⟪w, v'⟫_ℝ = ⟪f₀, displacementValueOp v'⟫_ℝ + ⟪f₂, partialTraceOp Γ₂ v'⟫_ℝ := by
  refine ⟨by rintro rfl v'; exact inner_forceVector_eq f₀ f₂ v', fun h ↦ ?_⟩
  apply ext_inner_right ℝ; intro v'; rw [h v', inner_forceVector_eq]
/-- `forceVector` preserves subtraction in `(f₀, f₂)`. -/
theorem forceVector_sub : (forceVector (f₀ - g₀) (f₂ - g₂) :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) =
    forceVector f₀ f₂ - forceVector g₀ g₂ := by
  apply ext_inner_right ℝ; intro v'
  rw [inner_forceVector_eq, inner_sub_left (forceVector f₀ f₂), inner_forceVector_eq,
    inner_forceVector_eq, inner_sub_left, inner_sub_left]; ring
/-- Norm bound for `forceVector f₀ f₂` in $V$. -/
theorem norm_forceVector_le :
    ‖(forceVector f₀ f₂ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)‖ ≤
      ‖(displacementValueOp :
        ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ * ‖f₀‖ +
      ‖(partialTraceOp Γ₂ :
        ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ * ‖f₂‖ := by
  rw [forceVector_def, LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v' ↦ ?_
  change |⟪f₀, displacementValueOp v'⟫_ℝ + ⟪f₂, partialTraceOp Γ₂ v'⟫_ℝ| ≤ _
  exact (((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (displacementValueOp.le_opNorm v') (norm_nonneg f₀))
      (mul_le_mul_of_nonneg_left ((partialTraceOp Γ₂).le_opNorm v') (norm_nonneg f₂)))).trans_eq
    (by ring)
end ForceVectorAPI
/-- Continuous applied-force trajectory $\mathbf{f} \in C([0, T]; V)$. -/
def forceTrajectory
    (f₀ : C(Icc (0 : ℝ) T, PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
    (f₂ : C(Icc (0 : ℝ) T, PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
      ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂)))) :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) where
  toFun t := forceVector (f₀ t) (f₂ t)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
    let C₀ := ‖(displacementValueOp :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖
    let C₂ := ‖(partialTraceOp Γ₂ :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖
    have hcont : Continuous (fun t : Icc (0 : ℝ) T ↦ C₀ * ‖f₀ t - f₀ t₀‖ + C₂ * ‖f₂ t - f₂ t₀‖) :=
      by fun_prop
    have hlt : C₀ * ‖f₀ t₀ - f₀ t₀‖ + C₂ * ‖f₂ t₀ - f₂ t₀‖ < ε := by
      simpa only [sub_self, norm_zero, mul_zero, add_zero] using hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hcont.continuousAt.tendsto.eventually (gt_mem_nhds hlt))
    exact ⟨δ, hδ, fun t ht ↦ by
      rw [dist_eq_norm, ← forceVector_sub]
      exact (norm_forceVector_le (f₀ t - f₀ t₀) (f₂ t - f₂ t₀)).trans_lt (hball ht)⟩
section ForceTrajectoryAPI
variable (f₀ g₀ : C(Icc (0 : ℝ) T, PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))
  (f₂ g₂ : C(Icc (0 : ℝ) T, PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2
    ((TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂))))
  (t : Icc (0 : ℝ) T) (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
@[simp, grind =] theorem forceTrajectory_apply :
    (forceTrajectory f₀ f₂ t : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) =
      forceVector (f₀ t) (f₂ t) := by rfl
/-- Riesz inner-product identity for `forceTrajectory f₀ f₂ t` on $V$. -/
@[grind =] theorem inner_forceTrajectory_eq :
    ⟪(forceTrajectory f₀ f₂ t : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
      v⟫_ℝ = ⟪f₀ t, displacementValueOp v⟫_ℝ + ⟪f₂ t, partialTraceOp Γ₂ v⟫_ℝ :=
  inner_forceVector_eq (f₀ t) (f₂ t) v
/-- Explicit set-integral representation of $(\mathbf{f}(t), \mathbf{v})_V$. -/
theorem inner_forceTrajectory_eq_setIntegral :
    ⟪(forceTrajectory f₀ f₂ t : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
      v⟫_ℝ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, f₀ t i x * displacementValueOp v i x) +
      ∫ x, (∑ i : Fin d, f₂ t i x * partialTraceOp Γ₂ v i x) ∂
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₂ :=
  inner_forceVector_eq_setIntegral (f₀ t) (f₂ t) v
/-- Uniform-norm Lipschitz estimate for `forceTrajectory` in `(f₀, f₂)`. -/
theorem norm_forceTrajectory_sub_le : ‖(forceTrajectory f₀ f₂ - forceTrajectory g₀ g₂ :
      C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))‖ ≤
      ‖(displacementValueOp :
        ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ * ‖f₀ - g₀‖ +
      ‖(partialTraceOp Γ₂ :
        ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ * ‖f₂ - g₂‖ := by
  have hC₀ := norm_nonneg (displacementValueOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)
  have hC₂ := norm_nonneg (partialTraceOp Γ₂ :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  rw [ContinuousMap.sub_apply, forceTrajectory_apply, forceTrajectory_apply, ← forceVector_sub]
  exact (norm_forceVector_le (f₀ s - g₀ s) (f₂ s - g₂ s)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((f₀ - g₀).norm_coe_le_norm s) hC₀)
      (mul_le_mul_of_nonneg_left ((f₂ - g₂).norm_coe_le_norm s) hC₂))
/-- Uniform-norm bound for `forceTrajectory f₀ f₂` in $C([0, T]; V)$. -/
theorem norm_forceTrajectory_le : ‖(forceTrajectory f₀ f₂ :
    C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))‖ ≤
    ‖(displacementValueOp :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ * ‖f₀‖ +
    ‖(partialTraceOp Γ₂ :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)‖ * ‖f₂‖ := by
  have hC₀ := norm_nonneg (displacementValueOp :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)
  have hC₂ := norm_nonneg (partialTraceOp Γ₂ :
    ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos →L[ℝ] _)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  rw [forceTrajectory_apply]; exact (norm_forceVector_le (f₀ s) (f₂ s)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (f₀.norm_coe_le_norm s) hC₀)
      (mul_le_mul_of_nonneg_left (f₂.norm_coe_le_norm s) hC₂))
end ForceTrajectoryAPI
/-- Time-independent admissible stress subset $\Sigma_0 \subseteq Q$. -/
def admissibleStressSetZero (hd : 0 < d)
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hΓ₁_meas : MeasurableSet Γ₁)
    (hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁)
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)) : Set (StressSpace Ω) :=
  {τ : StressSpace Ω | ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
    0 ≤ ⟪τ, strainOp v⟫_ℝ + contactFunctional F v}
/-- Time-dependent admissible stress set $\Sigma(t) \subseteq Q$. -/
def admissibleStressSet (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (t : Icc (0 : ℝ) T) : Set (StressSpace Ω) :=
  {τ : StressSpace Ω | ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
    ⟪f t, v⟫_ℝ ≤ ⟪τ, strainOp v⟫_ℝ + contactFunctional F v}
section AdmissibleStressAPI
variable (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (t : Icc (0 : ℝ) T) (τ : StressSpace Ω)
theorem admissibleStressSetZero_def :
    admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F =
      {τ' : StressSpace Ω | ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
        0 ≤ ⟪τ', strainOp v⟫_ℝ + contactFunctional F v} := by rfl
@[simp, grind =] theorem mem_admissibleStressSetZero_iff :
    τ ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F ↔
      ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
        0 ≤ ⟪τ, strainOp v⟫_ℝ + contactFunctional F v := by rfl
/-- `admissibleStressSetZero` is norm-closed in `StressSpace Ω`. -/
theorem isClosed_admissibleStressSetZero :
    IsClosed (admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F) := by
  have heq : admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F =
      ⋂ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
        {τ' : StressSpace Ω | 0 ≤ ⟪τ', strainOp v⟫_ℝ + contactFunctional F v} := by ext τ'; simp
  rw [heq]; exact isClosed_iInter fun _ ↦
    isClosed_le continuous_const ((continuous_id.inner continuous_const).add continuous_const)
/-- `admissibleStressSetZero` is convex in `StressSpace Ω`. -/
theorem convex_admissibleStressSetZero :
    Convex ℝ (admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F) := by
  intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab v
  have h1 := mul_nonneg ha (hτ₁ v); have h2 := mul_nonneg hb (hτ₂ v)
  have hc : contactFunctional F v = (a + b) * contactFunctional F v := by rw [hab, one_mul]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
theorem admissibleStressSet_def : admissibleStressSet F f t =
    {τ' : StressSpace Ω | ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ⟪f t, v⟫_ℝ ≤ ⟪τ', strainOp v⟫_ℝ + contactFunctional F v} := by rfl
@[simp, grind =] theorem mem_admissibleStressSet_iff : τ ∈ admissibleStressSet F f t ↔
    ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ⟪f t, v⟫_ℝ ≤ ⟪τ, strainOp v⟫_ℝ + contactFunctional F v := by rfl
/-- Translation decomposition $\Sigma(t) = \Sigma_0 + \boldsymbol{\varepsilon}(\mathbf{f}(t))$. -/
theorem admissibleStressSet_eq_image_add : admissibleStressSet F f t =
    (· + strainOp (f t)) '' admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F := by
  ext τ'; simp only [mem_admissibleStressSet_iff, Set.mem_image, mem_admissibleStressSetZero_iff]
  refine ⟨fun hτ ↦ ⟨τ' - strainOp (f t), fun v ↦ ?_, sub_add_cancel τ' _⟩, ?_⟩
  · rw [inner_sub_left, ← inner_eq_inner_strainOp (f t) v]; linarith [hτ v]
  · rintro ⟨τ₀, hτ₀, rfl⟩ v
    rw [inner_add_left, ← inner_eq_inner_strainOp (f t) v]; linarith [hτ₀ v]
/-- `admissibleStressSet F f t` is norm-closed in `StressSpace Ω`. -/
theorem isClosed_admissibleStressSet : IsClosed (admissibleStressSet F f t) := by
  have heq : admissibleStressSet F f t =
      ⋂ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
        {τ' : StressSpace Ω | ⟪f t, v⟫_ℝ ≤ ⟪τ', strainOp v⟫_ℝ + contactFunctional F v} := by
    ext τ'; simp
  rw [heq]; exact isClosed_iInter fun _ ↦
    isClosed_le continuous_const ((continuous_id.inner continuous_const).add continuous_const)
/-- `admissibleStressSet F f t` is convex in `StressSpace Ω`. -/
theorem convex_admissibleStressSet : Convex ℝ (admissibleStressSet F f t) := by
  intro τ₁ hτ₁ τ₂ hτ₂ a b ha hb hab v
  have h1 := mul_le_mul_of_nonneg_left (hτ₁ v) ha; have h2 := mul_le_mul_of_nonneg_left (hτ₂ v) hb
  have hc : contactFunctional F v = (a + b) * contactFunctional F v := by rw [hab, one_mul]
  have hf : ⟪f t, v⟫_ℝ = (a + b) * ⟪f t, v⟫_ℝ := by rw [hab, one_mul]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
end AdmissibleStressAPI
section NonemptyAdmissibleStress
variable {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
/-- Under $F \ge 0$ a.e. on $\Gamma_3$, `0 ∈ admissibleStressSetZero`. -/
theorem zero_mem_admissibleStressSetZero (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F) :
    (0 : StressSpace Ω) ∈ admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F := by
  rw [mem_admissibleStressSetZero_iff]; intro v
  rw [inner_zero_left, zero_add]; exact contactFunctional_nonneg hF v
/-- Under $F \ge 0$ a.e. on $\Gamma_3$, `admissibleStressSetZero` is nonempty. -/
theorem nonempty_admissibleStressSetZero (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F) :
    (admissibleStressSetZero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos F).Nonempty :=
  ⟨0, zero_mem_admissibleStressSetZero hF⟩
/-- Under $F \ge 0$ a.e. on $\Gamma_3$, `strainOp (f t) ∈ admissibleStressSet F f t`. -/
theorem strainOp_mem_admissibleStressSet (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (t : Icc (0 : ℝ) T) : strainOp (f t) ∈ admissibleStressSet F f t := by
  rw [admissibleStressSet_eq_image_add]; exact ⟨0, zero_mem_admissibleStressSetZero hF, zero_add _⟩
/-- Under $F \ge 0$ a.e. on $\Gamma_3$, `admissibleStressSet F f t` is nonempty. -/
theorem nonempty_admissibleStressSet (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (t : Icc (0 : ℝ) T) : (admissibleStressSet F f t).Nonempty :=
  ⟨strainOp (f t), strainOp_mem_admissibleStressSet hF f t⟩
end NonemptyAdmissibleStress
end ContactFunctionalAndForces

/-! ### Section 4: Variational Formulations and Cyclic Duality -/

section VariationalProblemsAndEquivalence
variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))} {hΓ₁_meas : MeasurableSet Γ₁}
  {hΓ₁_sub : Γ₁ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hΓ₁_pos : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}
  {Γ₃ : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
/-- **Problem $\mathcal{P}_1^V$ (displacement variational inequality)**. -/
def IsDisplacementSolution (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    Prop :=
  ∀ (t : Icc (0 : ℝ) T) (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
    ⟪f t, v - u t⟫_ℝ ≤ ⟪displacementElasticityOp 𝒜 (u t), v - u t⟫_ℝ +
      ⟪displacementRelaxationOp hT ℬ u t, v - u t⟫_ℝ +
      contactFunctional F v - contactFunctional F (u t)
/-- **Problem $\mathcal{P}_2^V$ (stress variational inequality)**. -/
def IsStressSolution (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (σ : C(Icc (0 : ℝ) T, StressSpace Ω)) : Prop :=
  ∀ t : Icc (0 : ℝ) T, σ t ∈ admissibleStressSet F f t ∧ ∀ τ ∈ admissibleStressSet F f t,
    0 ≤ ⟪stressComplianceEquiv h𝒜 (σ t), τ - σ t⟫_ℝ +
      ⟪stressRelaxationResolvent hT h𝒜 ℬ σ t, τ - σ t⟫_ℝ
/-- **Problem $\mathcal{P}_3^V$ (strain normal-cone inclusion)**. -/
def IsStrainSolution (hT : 0 ≤ T) (𝒜 : FourthOrderTensorSpace d Ω)
    (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (ω : C(Icc (0 : ℝ) T, StressSpace Ω)) : Prop :=
  ∀ t : Icc (0 : ℝ) T, -ω t ∈ VariationalAnalysis.convexNormalCone (admissibleStressSet F f t)
    (stressElasticityOp 𝒜 (ω t) + stressRelaxationOp hT ℬ ω t)
section SolutionUnfolding
variable (hT : 0 ≤ T) {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω))
  (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
  (f u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
  (σ ω : C(Icc (0 : ℝ) T, StressSpace Ω))
theorem isDisplacementSolution_def (𝒜' : FourthOrderTensorSpace d Ω) :
    IsDisplacementSolution hT 𝒜' ℬ F f u =
      (∀ (t : Icc (0 : ℝ) T) (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
        ⟪f t, v - u t⟫_ℝ ≤ ⟪displacementElasticityOp 𝒜' (u t), v - u t⟫_ℝ +
          ⟪displacementRelaxationOp hT ℬ u t, v - u t⟫_ℝ +
          contactFunctional F v - contactFunctional F (u t)) := by rfl
@[simp, grind =] theorem isDisplacementSolution_iff (𝒜' : FourthOrderTensorSpace d Ω) :
    IsDisplacementSolution hT 𝒜' ℬ F f u ↔
      ∀ (t : Icc (0 : ℝ) T) (v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
        ⟪f t, v - u t⟫_ℝ ≤ ⟪displacementElasticityOp 𝒜' (u t), v - u t⟫_ℝ +
          ⟪displacementRelaxationOp hT ℬ u t, v - u t⟫_ℝ +
          contactFunctional F v - contactFunctional F (u t) := by rfl
theorem isStressSolution_def : IsStressSolution hT h𝒜 ℬ F f σ =
    (∀ t : Icc (0 : ℝ) T, σ t ∈ admissibleStressSet F f t ∧ ∀ τ ∈ admissibleStressSet F f t,
      0 ≤ ⟪stressComplianceEquiv h𝒜 (σ t), τ - σ t⟫_ℝ +
        ⟪stressRelaxationResolvent hT h𝒜 ℬ σ t, τ - σ t⟫_ℝ) := by rfl
@[simp, grind =] theorem isStressSolution_iff : IsStressSolution hT h𝒜 ℬ F f σ ↔
    ∀ t : Icc (0 : ℝ) T, σ t ∈ admissibleStressSet F f t ∧ ∀ τ ∈ admissibleStressSet F f t,
      0 ≤ ⟪stressComplianceEquiv h𝒜 (σ t), τ - σ t⟫_ℝ +
        ⟪stressRelaxationResolvent hT h𝒜 ℬ σ t, τ - σ t⟫_ℝ := by rfl
theorem isStrainSolution_def (𝒜' : FourthOrderTensorSpace d Ω) : IsStrainSolution hT 𝒜' ℬ F f ω =
      (∀ t : Icc (0 : ℝ) T, -ω t ∈ VariationalAnalysis.convexNormalCone (admissibleStressSet F f t)
        (stressElasticityOp 𝒜' (ω t) + stressRelaxationOp hT ℬ ω t)) := by rfl
@[simp, grind =] theorem isStrainSolution_iff (𝒜' : FourthOrderTensorSpace d Ω) :
    IsStrainSolution hT 𝒜' ℬ F f ω ↔
      ∀ t : Icc (0 : ℝ) T, -ω t ∈ VariationalAnalysis.convexNormalCone (admissibleStressSet F f t)
        (stressElasticityOp 𝒜' (ω t) + stressRelaxationOp hT ℬ ω t) := by rfl
end SolutionUnfolding
section Propositions
variable {hT : 0 ≤ T} {m_𝒜 : ℝ} {𝒜 : FourthOrderTensorSpace d Ω}
  {ℬ : C(Icc (0 : ℝ) T, FourthOrderTensorSpace d Ω)}
  {F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃)}
  {f u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)}
  {σ ω : C(Icc (0 : ℝ) T, StressSpace Ω)}
private lemma energy_eq_and_admissible_of_forall_ineq
    (F : Lp ℝ 2 ((TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃))
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (t : Icc (0 : ℝ) T) (τ : StressSpace Ω)
    (u₀ : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)
    (hineq : ∀ v : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos,
      ⟪f t, v - u₀⟫_ℝ ≤ ⟪τ, strainOp (v - u₀)⟫_ℝ + contactFunctional F v - contactFunctional F u₀) :
    (⟪τ, strainOp u₀⟫_ℝ + contactFunctional F u₀ = ⟪f t, u₀⟫_ℝ) ∧
      τ ∈ admissibleStressSet F f t := by
  have htwo := hineq ((2 : ℝ) • u₀)
  rw [show (2 : ℝ) • u₀ - u₀ = u₀ by rw [two_smul, add_sub_cancel_right],
    contactFunctional_smul_of_nonneg F (by norm_num : (0 : ℝ) ≤ 2) u₀] at htwo
  have hzero := hineq 0
  rw [zero_sub, inner_neg_right, map_neg, inner_neg_right, contactFunctional_zero] at hzero
  have heq : ⟪τ, strainOp u₀⟫_ℝ + contactFunctional F u₀ = ⟪f t, u₀⟫_ℝ := by linarith
  refine ⟨heq, (mem_admissibleStressSet_iff F f t τ).mpr fun v ↦ ?_⟩
  have hv := hineq v; rw [inner_sub_right, map_sub, inner_sub_right] at hv; linarith
/-- Instantaneous energy balance along any displacement solution of Problem $\mathcal{P}_1^V$. -/
theorem inner_stress_add_contactFunctional_eq_of_isDisplacementSolution
    (hu : IsDisplacementSolution hT 𝒜 ℬ F f u) (t : Icc (0 : ℝ) T) :
    ⟪stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u) t, strainOp (u t)⟫_ℝ +
      contactFunctional F (u t) = ⟪f t, u t⟫_ℝ := by
  refine (energy_eq_and_admissible_of_forall_ineq F f t
    (stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u) t) (u t) fun v ↦ ?_).1
  rw [stressConstitutiveMap_apply, strainTrajectory_apply,
    ← inner_displacementElasticityOp_add_displacementRelaxationOp hT 𝒜 ℬ u t (v - u t)]
  exact (isDisplacementSolution_iff hT ℬ F f u 𝒜).mp hu t v
/-- Admissibility $\boldsymbol{\sigma}(t) \in \Sigma(t)$ along any solution of $\mathcal{P}_1^V$. -/
theorem stress_mem_admissibleStressSet_of_isDisplacementSolution
    (hu : IsDisplacementSolution hT 𝒜 ℬ F f u) (t : Icc (0 : ℝ) T) :
    stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u) t ∈ admissibleStressSet F f t := by
  refine (energy_eq_and_admissible_of_forall_ineq F f t
    (stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u) t) (u t) fun v ↦ ?_).2
  rw [stressConstitutiveMap_apply, strainTrajectory_apply,
    ← inner_displacementElasticityOp_add_displacementRelaxationOp hT 𝒜 ℬ u t (v - u t)]
  exact (isDisplacementSolution_iff hT ℬ F f u 𝒜).mp hu t v
/-- **Displacement-to-Stress Reduction ($\mathcal{P}_1^V \Rightarrow \mathcal{P}_2^V$)**. -/
theorem isStressSolution_of_isDisplacementSolution (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (hu : IsDisplacementSolution hT 𝒜 ℬ F f u) :
    IsStressSolution hT h𝒜 ℬ F f (stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u)) := by
  set σ₀ := stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u); rw [isStressSolution_iff]; intro t
  refine ⟨stress_mem_admissibleStressSet_of_isDisplacementSolution hu t, fun τ hτ ↦ ?_⟩
  have hinv : stressComplianceEquiv h𝒜 (σ₀ t) + stressRelaxationResolvent hT h𝒜 ℬ σ₀ t =
      strainOp (u t) := by
    simpa only [stressInverseConstitutiveMap_apply, strainTrajectory_apply] using
      DFunLike.congr_fun
        (stressInverseConstitutiveMap_stressConstitutiveMap hT h𝒜 ℬ (strainTrajectory u)) t
  rw [← inner_add_left, hinv, real_inner_comm, inner_sub_left]
  linarith [inner_stress_add_contactFunctional_eq_of_isDisplacementSolution hu t,
    (mem_admissibleStressSet_iff F f t τ).mp hτ (u t)]
/-- **Stress-to-Strain Reduction ($\mathcal{P}_2^V \Rightarrow \mathcal{P}_3^V$)**. -/
theorem isStrainSolution_of_isStressSolution (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜)
    (hσ : IsStressSolution hT h𝒜 ℬ F f σ) :
    IsStrainSolution hT 𝒜 ℬ F f (stressInverseConstitutiveMap hT h𝒜 ℬ σ) := by
  set ω₀ := stressInverseConstitutiveMap hT h𝒜 ℬ σ; rw [isStrainSolution_iff]; intro t
  have hfwd : stressElasticityOp 𝒜 (ω₀ t) + stressRelaxationOp hT ℬ ω₀ t = σ t := by
    simpa only [stressConstitutiveMap_apply] using
      DFunLike.congr_fun (stressConstitutiveMap_stressInverseConstitutiveMap hT h𝒜 ℬ σ) t
  rw [hfwd, VariationalAnalysis.mem_convexNormalCone_iff]
  obtain ⟨hmem, hineq⟩ := (isStressSolution_iff hT h𝒜 ℬ F f σ).mp hσ t; refine ⟨hmem, fun τ hτ ↦ ?_⟩
  have hpos := hineq τ hτ; rw [← inner_add_left, ← stressInverseConstitutiveMap_apply] at hpos
  rw [inner_neg_left]; linarith
/-- Kinematic compatibility: solutions of $\mathcal{P}_3^V$ lie in $\boldsymbol{\varepsilon}(V)$. -/
theorem exists_strainOp_eq_of_isStrainSolution (hω : IsStrainSolution hT 𝒜 ℬ F f ω)
    (t : Icc (0 : ℝ) T) :
    ∃ u_t : ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos, ω t = strainOp u_t := by
  set σ_t := stressElasticityOp 𝒜 (ω t) + stressRelaxationOp hT ℬ ω t; obtain ⟨hmem, hcone⟩ :=
    VariationalAnalysis.mem_convexNormalCone_iff.mp ((isStrainSolution_iff hT ℬ F f ω 𝒜).mp hω t)
  refine (mem_range_strainOp_iff_forall_inner_eq_zero hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos
    (ω t)).mpr fun z hz ↦ ?_
  have hplus : σ_t + z ∈ admissibleStressSet F f t :=
    (mem_admissibleStressSet_iff F f t _).mpr fun v ↦ by
      rw [inner_add_left, hz v, add_zero]; exact (mem_admissibleStressSet_iff F f t σ_t).mp hmem v
  have hminus : σ_t - z ∈ admissibleStressSet F f t :=
    (mem_admissibleStressSet_iff F f t _).mpr fun v ↦ by
      rw [inner_sub_left, hz v, sub_zero]; exact (mem_admissibleStressSet_iff F f t σ_t).mp hmem v
  have h1 := hcone (σ_t + z) hplus; rw [show σ_t + z - σ_t = z by abel, inner_neg_left] at h1
  have h2 := hcone (σ_t - z) hminus
  rw [show σ_t - z - σ_t = -z by abel, inner_neg_left, inner_neg_right, neg_neg] at h2; linarith
/-- Pointwise strain recovery $\boldsymbol{\omega}(t) =
\boldsymbol{\varepsilon}(G\boldsymbol{\omega}(t))$ for solutions of $\mathcal{P}_3^V$. -/
theorem eq_strainOp_strainLeftInverseOp_of_isStrainSolution (hω : IsStrainSolution hT 𝒜 ℬ F f ω)
    (t : Icc (0 : ℝ) T) : ω t = strainOp (strainLeftInverseOp (ω t) :
      ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) := by
  obtain ⟨u_t, hu_t⟩ := exists_strainOp_eq_of_isStrainSolution hω t
  rw [hu_t, strainLeftInverseOp_strainOp]
/-- Trajectory strain recovery `strainTrajectory (strainLeftInverseTrajectory ω) = ω`. -/
theorem strainTrajectory_strainLeftInverseTrajectory_of_isStrainSolution
    (hω : IsStrainSolution hT 𝒜 ℬ F f ω) : strainTrajectory (strainLeftInverseTrajectory ω :
      C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) = ω :=
  ContinuousMap.ext fun t ↦ (eq_strainOp_strainLeftInverseOp_of_isStrainSolution hω t).symm
/-- **Strain-to-Displacement Reduction ($\mathcal{P}_3^V \Rightarrow \mathcal{P}_1^V$)**. -/
theorem isDisplacementSolution_strainLeftInverseTrajectory_of_isStrainSolution
    (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (hω : IsStrainSolution hT 𝒜 ℬ F f ω) :
    IsDisplacementSolution hT 𝒜 ℬ F f (strainLeftInverseTrajectory ω) := by
  set u₀ : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos) :=
    strainLeftInverseTrajectory ω
  have htraj : strainTrajectory u₀ = ω :=
    strainTrajectory_strainLeftInverseTrajectory_of_isStrainSolution hω
  rw [isDisplacementSolution_iff]; intro t v
  have hω_t : ω t = strainOp (u₀ t) := eq_strainOp_strainLeftInverseOp_of_isStrainSolution hω t
  set σ_t := stressElasticityOp 𝒜 (ω t) + stressRelaxationOp hT ℬ ω t; obtain ⟨hσ_mem, hcone⟩ :=
    VariationalAnalysis.mem_convexNormalCone_iff.mp ((isStrainSolution_iff hT ℬ F f ω 𝒜).mp hω t)
  obtain ⟨ξ, hξ⟩ := exists_subgradient_contactFunctional hF (u₀ t)
  let τ₀ : StressSpace Ω := strainOp (f t - ξ)
  have hτ₀_prop := energy_eq_and_admissible_of_forall_ineq F f t τ₀ (u₀ t) fun w ↦ by
    change ⟪f t, w - u₀ t⟫_ℝ ≤ ⟪strainOp (f t - ξ), strainOp (w - u₀ t)⟫_ℝ +
      contactFunctional F w - contactFunctional F (u₀ t)
    rw [← inner_eq_inner_strainOp, inner_sub_left]; linarith [hξ w]
  have hcone_τ₀ : -(⟪τ₀, strainOp (u₀ t)⟫_ℝ - ⟪σ_t, strainOp (u₀ t)⟫_ℝ) ≤ 0 := by
    rw [← inner_sub_left, real_inner_comm, ← inner_neg_left, ← hω_t]; exact hcone τ₀ hτ₀_prop.2
  have henergy : ⟪σ_t, strainOp (u₀ t)⟫_ℝ + contactFunctional F (u₀ t) = ⟪f t, u₀ t⟫_ℝ :=
    le_antisymm (by linarith [hτ₀_prop.1])
      ((mem_admissibleStressSet_iff F f t σ_t).mp hσ_mem (u₀ t))
  have hσ_v : ⟪f t, v⟫_ℝ ≤ ⟪σ_t, strainOp v⟫_ℝ + contactFunctional F v :=
    (mem_admissibleStressSet_iff F f t σ_t).mp hσ_mem v
  have hv_ineq : ⟪f t, v - u₀ t⟫_ℝ ≤
      ⟪σ_t, strainOp (v - u₀ t)⟫_ℝ + contactFunctional F v - contactFunctional F (u₀ t) := by
    rw [inner_sub_right, map_sub, inner_sub_right]; linarith
  have hσ_eq : σ_t = stressElasticityOp 𝒜 (strainOp (u₀ t)) +
      stressRelaxationOp hT ℬ (strainTrajectory u₀) t := by dsimp only [σ_t]; rw [hω_t, htraj]
  rw [inner_displacementElasticityOp_add_displacementRelaxationOp, ← hσ_eq]; exact hv_ineq
/-- **Existence of Compatible Displacement Solution from Strain Solution**. -/
theorem exists_isDisplacementSolution_of_isStrainSolution
    (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (hω : IsStrainSolution hT 𝒜 ℬ F f ω) :
    ∃ u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos),
      (∀ t : Icc (0 : ℝ) T, ω t = strainOp (u t)) ∧ IsDisplacementSolution hT 𝒜 ℬ F f u :=
  ⟨strainLeftInverseTrajectory ω, eq_strainOp_strainLeftInverseOp_of_isStrainSolution hω,
    isDisplacementSolution_strainLeftInverseTrajectory_of_isStrainSolution hF hω⟩
/-- Duality equivalence between Problems $\mathcal{P}_2^V$ and $\mathcal{P}_3^V$. -/
theorem isStressSolution_stressConstitutiveMap_iff_isStrainSolution
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (f : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos))
    (ω : C(Icc (0 : ℝ) T, StressSpace Ω)) :
    IsStressSolution hT h𝒜 ℬ F f (stressConstitutiveMap hT 𝒜 ℬ ω) ↔
      IsStrainSolution hT 𝒜 ℬ F f ω := by
  refine ⟨fun hσ ↦ ?_, fun hω ↦ ?_⟩
  · simpa only [stressInverseConstitutiveMap_stressConstitutiveMap] using
      isStrainSolution_of_isStressSolution h𝒜 hσ
  · rw [← strainTrajectory_strainLeftInverseTrajectory_of_isStrainSolution hω]
    exact isStressSolution_of_isDisplacementSolution h𝒜
      (isDisplacementSolution_strainLeftInverseTrajectory_of_isStrainSolution hF hω)
/-- Equivalence between Problems $\mathcal{P}_1^V$ and $\mathcal{P}_3^V$ via `strainTrajectory`. -/
theorem isStrainSolution_strainTrajectory_iff_isDisplacementSolution
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (f u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    IsStrainSolution hT 𝒜 ℬ F f (strainTrajectory u) ↔ IsDisplacementSolution hT 𝒜 ℬ F f u := by
  refine ⟨fun hω ↦ ?_, fun hu ↦ ?_⟩
  · simpa only [strainLeftInverseTrajectory_strainTrajectory] using
      isDisplacementSolution_strainLeftInverseTrajectory_of_isStrainSolution hF hω
  · simpa only [stressInverseConstitutiveMap_stressConstitutiveMap] using
      isStrainSolution_of_isStressSolution h𝒜 (isStressSolution_of_isDisplacementSolution h𝒜 hu)
/-- Equivalence between Problems $\mathcal{P}_1^V$ and $\mathcal{P}_2^V$. -/
theorem isStressSolution_stressConstitutiveMap_strainTrajectory_iff_isDisplacementSolution
    (h𝒜 : IsUniformlyEllipticTensor m_𝒜 𝒜) (hF : 0 ≤ᵐ[(TauCeti.PDE.euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃] F)
    (f u : C(Icc (0 : ℝ) T, ClampedDisplacementSpace hd hΩ hconn hΓ₁_meas hΓ₁_sub hΓ₁_pos)) :
    IsStressSolution hT h𝒜 ℬ F f (stressConstitutiveMap hT 𝒜 ℬ (strainTrajectory u)) ↔
      IsDisplacementSolution hT 𝒜 ℬ F f u :=
  (isStressSolution_stressConstitutiveMap_iff_isStrainSolution h𝒜 hF f (strainTrajectory u)).trans
    (isStrainSolution_strainTrajectory_iff_isDisplacementSolution h𝒜 hF f u)
end Propositions
end VariationalProblemsAndEquivalence

/-! ### Section 5: Pointwise Rigid-Plastic and Frictionless Contact Inequalities -/

section RigidPlasticContact
/-- Pointwise rigid-plastic normal contact interface law with yield limit $F \in \mathbb{R}$. -/
def RigidPlasticContactLaw (F u_ν σ_ν : ℝ) : Prop :=
  (u_ν < 0 → σ_ν = 0) ∧ (u_ν = 0 → -F ≤ σ_ν ∧ σ_ν ≤ 0) ∧ (0 < u_ν → σ_ν = -F)
theorem rigidPlasticContactLaw_def (F u_ν σ_ν : ℝ) : RigidPlasticContactLaw F u_ν σ_ν =
    ((u_ν < 0 → σ_ν = 0) ∧ (u_ν = 0 → -F ≤ σ_ν ∧ σ_ν ≤ 0) ∧ (0 < u_ν → σ_ν = -F)) := by rfl
@[simp, grind =] theorem rigidPlasticContactLaw_iff (F u_ν σ_ν : ℝ) :
    RigidPlasticContactLaw F u_ν σ_ν ↔
      (u_ν < 0 → σ_ν = 0) ∧ (u_ν = 0 → -F ≤ σ_ν ∧ σ_ν ≤ 0) ∧ (0 < u_ν → σ_ν = -F) := by rfl
/-- Non-vacuity: for every $F \ge 0$ and $u_\nu \in \mathbb{R}$, an admissible $\sigma_\nu$ exists.
-/
theorem exists_rigidPlasticContactLaw {F : ℝ} (hF : 0 ≤ F) (u_ν : ℝ) :
    ∃ σ_ν : ℝ, RigidPlasticContactLaw F u_ν σ_ν := by
  rcases lt_trichotomy u_ν 0 with hu | rfl | hu
  · exact ⟨0, (rigidPlasticContactLaw_iff F u_ν 0).mpr
      ⟨fun _ ↦ rfl, fun h ↦ absurd h hu.ne, fun h ↦ absurd h hu.not_gt⟩⟩
  · exact ⟨0, (rigidPlasticContactLaw_iff F 0 0).mpr
      ⟨fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ⟨by linarith, le_rfl⟩,
        fun h ↦ absurd h (lt_irrefl 0)⟩⟩
  · exact ⟨-F, (rigidPlasticContactLaw_iff F u_ν (-F)).mpr
      ⟨fun h ↦ absurd h hu.not_gt, fun h ↦ absurd h hu.ne', fun _ ↦ rfl⟩⟩
/-- Tensile normal stress $\sigma_\nu > 0$ at contact ($u_\nu \ge 0$, $F \ge 0$) violates
`RigidPlasticContactLaw`. -/
theorem not_rigidPlasticContactLaw_of_pos {F u_ν σ_ν : ℝ} (hF : 0 ≤ F) (hu : 0 ≤ u_ν)
    (hσ : 0 < σ_ν) : ¬ RigidPlasticContactLaw F u_ν σ_ν := by
  rw [rigidPlasticContactLaw_iff]; rintro ⟨_, h0, hpos⟩; rcases eq_or_lt_of_le hu with rfl | hu_pos
  · linarith [(h0 rfl).2]
  · linarith [hpos hu_pos]
/-- Scalar variational inequality induced by `RigidPlasticContactLaw`. -/
theorem nonneg_of_rigidPlasticContactLaw {F u_ν σ_ν : ℝ} (hF : 0 ≤ F)
    (hc : RigidPlasticContactLaw F u_ν σ_ν) (v_ν : ℝ) :
    0 ≤ σ_ν * (v_ν - u_ν) + F * max v_ν 0 - F * max u_ν 0 := by
  obtain ⟨hneg, hzero, hpos⟩ := (rigidPlasticContactLaw_iff F u_ν σ_ν).mp hc
  rcases lt_trichotomy u_ν 0 with hu | rfl | hu
  · rw [hneg hu, max_eq_right hu.le, zero_mul, mul_zero, zero_add, sub_zero]
    exact mul_nonneg hF (le_max_right v_ν 0)
  · obtain ⟨hFσ, hσ0⟩ := hzero rfl; rw [sub_zero, max_self, mul_zero, sub_zero]
    rcases le_or_gt v_ν 0 with hv | hv
    · rw [max_eq_right hv, mul_zero, add_zero]; exact mul_nonneg_of_nonpos_of_nonpos hσ0 hv
    · rw [max_eq_left hv.le, ← add_mul]; exact mul_nonneg (by linarith) hv.le
  · rw [hpos hu, max_eq_left hu.le]
    have hlin : -F * (v_ν - u_ν) + F * max v_ν 0 - F * u_ν = F * (max v_ν 0 - v_ν) := by ring
    rw [hlin]; exact mul_nonneg hF (sub_nonneg.mpr (le_max_left v_ν 0))
/-- Vanishing shear traction $\boldsymbol{\sigma}_{\mathrm{vec}} - \sigma_\nu \boldsymbol{\nu} =
\mathbf{0}$ for unit $\boldsymbol{\nu}$ gives $\langle \boldsymbol{\sigma}_{\mathrm{vec}},
\boldsymbol{\nu} \rangle = \sigma_\nu$. -/
theorem inner_normal_eq_of_frictionless {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ_ν : ℝ} {ν σ_vec : E} (hν : ⟪ν, ν⟫_ℝ = 1) (hτ : σ_vec - σ_ν • ν = 0) :
    ⟪σ_vec, ν⟫_ℝ = σ_ν := by
  rw [sub_eq_zero.mp hτ, real_inner_smul_left, hν, mul_one]
/-- Pointwise vector traction variational inequality for rigid-plastic frictionless contact. -/
theorem nonneg_inner_of_rigidPlasticContactLaw {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F σ_ν : ℝ} {ν σ_vec u_vec : E} (hF : 0 ≤ F)
    (hc : RigidPlasticContactLaw F ⟪u_vec, ν⟫_ℝ σ_ν) (hτ : σ_vec - σ_ν • ν = 0) (v_vec : E) :
    0 ≤ ⟪σ_vec, v_vec - u_vec⟫_ℝ + F * max ⟪v_vec, ν⟫_ℝ 0 - F * max ⟪u_vec, ν⟫_ℝ 0 := by
  have hinner : ⟪σ_vec, v_vec - u_vec⟫_ℝ = σ_ν * (⟪v_vec, ν⟫_ℝ - ⟪u_vec, ν⟫_ℝ) := by
    rw [sub_eq_zero.mp hτ, real_inner_smul_left, inner_sub_right, real_inner_comm ν v_vec,
      real_inner_comm ν u_vec]
  rw [hinner]; exact nonneg_of_rigidPlasticContactLaw hF hc ⟪v_vec, ν⟫_ℝ
/-- Unit-normal vector traction variational inequality and traction norm identity. -/
theorem nonneg_inner_of_rigidPlasticContactLaw_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : ℝ} {ν σ_vec u_vec : E} (hF : 0 ≤ F) (hν : ⟪ν, ν⟫_ℝ = 1)
    (hc : RigidPlasticContactLaw F ⟪u_vec, ν⟫_ℝ ⟪σ_vec, ν⟫_ℝ)
    (hτ : σ_vec - ⟪σ_vec, ν⟫_ℝ • ν = 0) (v_vec : E) :
    0 ≤ ⟪σ_vec, v_vec - u_vec⟫_ℝ + F * max ⟪v_vec, ν⟫_ℝ 0 - F * max ⟪u_vec, ν⟫_ℝ 0 ∧
      ‖σ_vec‖ = |⟪σ_vec, ν⟫_ℝ| := by
  refine ⟨nonneg_inner_of_rigidPlasticContactLaw hF hc hτ v_vec, ?_⟩; have hν_norm : ‖ν‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [← real_inner_self_eq_norm_sq, hν])).resolve_right
      (by linarith [norm_nonneg ν])
  nth_rw 1 [sub_eq_zero.mp hτ]; rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
end RigidPlasticContact
end Papers.arxiv_2309_04356
end
