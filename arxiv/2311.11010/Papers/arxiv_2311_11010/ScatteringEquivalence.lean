module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "Full Waveform Inversion and
   Lagrange Multipliers", arXiv:2311.11010 (arXiv:2311.11010v1), https://arxiv.org/abs/2311.11010v1,
   DOI: https://doi.org/10.1093/gji/ggae148. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2311_11010.AdjointState
public import Papers.arxiv_2311_11010.AugmentedLagrangian
public import Papers.arxiv_2311_11010.LippmannSchwinger
public import Papers.arxiv_2311_11010.PenaltyMethod
public import Papers.arxiv_2311_11010.WaveOperator

/-!
# Cross-Section Unification of Lagrangian and Scattering FWI Iterations

This module formalizes the cross-section equivalences of Sections 3–4 and the complete unification
diagram of Figure 1 in Ali Gholami, *Full Waveform Inversion and Lagrange
Multipliers* (`arXiv:2311.11010v1`), under standard Lean axioms:

1. **Large-penalty limit from quadratic penalty / WRI to standard adjoint-state FWI**: as
   $\mu \to +\infty$, `wmiWavefield` and `mwiWavefield` converge to `adjointStateWavefield`,
   `mwiMultiplier` and `wmiMultiplier` converge to `adjointStateMultiplier`, and under positive
   temporal illumination `wmiModelNext` and `mwiModelNext` converge to `adjointStateModelNext`.
2. **Split Gauss–Newton adjoint approximation ↔ standard adjoint-state FWI (`sgnAdjointLambda`,
   `splitGaussNewton_adjoint_eq_adjointState`)**: approximating the Split Gauss–Newton multiplier
   equation $S(m)\lambda^+ = \delta d(m)$ by the scaled adjoint operator
   $\lambda^+ = \alpha S(m)^\top \delta d(m)$ and solving the constitutive equation in least
   squares reproduces `adjointStateWavefield`, $\alpha \cdot$`adjointStateMultiplier`, and
   `adjointStateModelNext`.
3. **Damped-LS Split Gauss–Seidel ↔ multiplier/wavefield penalty and WRI (`sgsDampedLambda`,
   `sgsDampedWavefield`, `sgsDampedModelNext`, `sgsDamped_penalty_wri_tfae`)**: Tikhonov damped
   least-squares solution of $S(m)\lambda^+ \approx \delta d(m)$ via `Matrix.tikhonovObjective`
   and `Matrix.tikhonovMatrix` coincides identically with `mwiScaledLambda` (`= \mu^{-1}`
   `mwiMultiplier`), `mwiScaledWavefield` (`= mwiWavefield = wmiWavefield`), and
   `mwiScaledModelNext` (`= mwiModelNext ... \mu^{-1} = wmiModelNext ... \mu^{-1}`), satisfying
   `IsWriStep`.
4. **Damped-LS four-step error iteration ↔ MOALM and IR-WRI (`errorDampedLambda`,
   `errorDampedWavefield`, `errorDampedModelNext`, `errorDampedNext`,
   `errorDamped_trajectory_eq_moalm_and_irwri`)**: Tikhonov damped least-squares solution of the
   four-step error-variable iteration under $\varepsilon = \mu^{-1} w$ matches `MOALM` and `IR-WRI`
   at step length $\alpha = \mu^{-1}$ both step-by-step and across arbitrary $\mathbb{N}$-indexed
   multi-step trajectories, and reduces at $\varepsilon = 0$ to damped Split Gauss–Seidel.
5. **Complete Figure 1 diagram and joint causal 1D acoustic wave benchmark
   (`exists_joint_causal_fwi_unification_benchmark`)**: concrete 2-grid-point, 2-time-step,
   sparse 1-receiver heterogeneous causal wave witness simultaneously instantiating all hypotheses
   and unification equalities with nonzero data residual, nonzero multipliers, and strictly
   positive temporal illumination across all three algorithmic families.

## Main declarations

* `Papers.arxiv_2311_11010.tendsto_wmiWavefield_atTop_adjointState`,
  `Papers.arxiv_2311_11010.tendsto_mwiMultiplier_atTop_adjointState`,
  `Papers.arxiv_2311_11010.tendsto_wmiMultiplier_atTop_adjointState`,
  `Papers.arxiv_2311_11010.tendsto_wmiModelNext_atTop_adjointState`,
  `Papers.arxiv_2311_11010.tendsto_mwiModelNext_atTop_adjointState`
* `Papers.arxiv_2311_11010.scatteringMatrix_transpose_fwiDataResidual_eq_adjointStateMultiplier`,
  `Papers.arxiv_2311_11010.sgnAdjointLambda`,
  `Papers.arxiv_2311_11010.splitGaussNewton_adjoint_eq_adjointState`
* `Papers.arxiv_2311_11010.sgsDampedLambda`, `Papers.arxiv_2311_11010.sgsDampedWavefield`,
  `Papers.arxiv_2311_11010.sgsDampedModelNext`,
  `Papers.arxiv_2311_11010.forall_tikhonovObjective_le_iff_eq_sgsDampedLambda`,
  `Papers.arxiv_2311_11010.sgsDamped_penalty_wri_tfae`
* `Papers.arxiv_2311_11010.errorDampedLambda`, `Papers.arxiv_2311_11010.errorDampedWavefield`,
  `Papers.arxiv_2311_11010.errorDampedModelNext`, `Papers.arxiv_2311_11010.errorDampedNext`,
  `Papers.arxiv_2311_11010.IsErrorDampedTrajectory`,
  `Papers.arxiv_2311_11010.IsMoalmTrajectory`, `Papers.arxiv_2311_11010.IsIrwriTrajectory`,
  `Papers.arxiv_2311_11010.errorDamped_trajectory_eq_moalm_and_irwri`
* `Papers.arxiv_2311_11010.exists_joint_causal_fwi_unification_benchmark`

## Source correspondence

Read against `2023_multiplier.tex` and Figure 1
(`chart_compare2.pdf`, `arXiv:2311.11010v1`):
* `\label{redused2}` ← `\label{WMI_penalty}`, `\label{MWI_penalty}` ($\mu \to +\infty$):
  `tendsto_wmiWavefield_atTop_adjointState`, `tendsto_mwiWavefield_atTop_adjointState`,
  `tendsto_mwiMultiplier_atTop_adjointState`, `tendsto_wmiMultiplier_atTop_adjointState`,
  `tendsto_wmiModelNext_atTop_adjointState`, `tendsto_mwiModelNext_atTop_adjointState`.
* `\label{SGN}` → `\label{redused2}` (`\label{chart}` bottom-left):
  `scatteringMatrix_transpose_fwiDataResidual_eq_adjointStateMultiplier`, `sgnAdjointLambda`,
  `splitGaussNewton_adjoint_eq_adjointState`.
* `\label{SGS}` → `\label{MWI_penalty2}` ↔ `\label{MWI_penalty}` ↔ `\label{WMI_penalty}` ↔
  `\label{WRI}` (`\label{chart}` bottom-right): `sgsDampedLambda`, `sgsDampedWavefield`,
  `sgsDampedModelNext`, `isLeast_tikhonovObjective_sgsDampedLambda`,
  `forall_tikhonovObjective_le_iff_eq_sgsDampedLambda`, `sgsDampedLambda_eq_mwiScaledLambda`,
  `sgsDampedWavefield_eq_wmiWavefield`, `sgsDampedModelNext_eq_wmiModelNext`, `isWriStep_sgsDamped`,
  `sgsDamped_penalty_wri_tfae`.
* `\label{Pair5_iter}` → `\label{MOALM}` ↔ `\label{IRWRI}` (`\label{chart}` bottom-middle):
  `errorDampedLambda`, `errorDampedWavefield`, `errorDampedModelNext`, `errorDampedNext`,
  `forall_tikhonovObjective_le_iff_eq_errorDampedLambda`,
  `errorDampedLambda_eq_inv_smul_moalmMultiplier`, `errorDampedWavefield_eq_irwriWavefield`,
  `errorDampedModelNext_eq_irwriModelNext`, `errorDampedNext_eq_inv_smul_irwriDualNext`,
  `isAdmmIrwriStep_errorDamped`, `errorDamped_trajectory_eq_moalm_and_irwri`.
* `\label{chart}` complete diagram & joint intended-domain non-vacuity:
  `figure1_scattering_lagrangian_unification`, `exists_joint_causal_fwi_unification_benchmark`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2311_11010

/-! ### 1. Large-Penalty Limit from Quadratic Penalty / WRI to Standard Adjoint-State FWI -/

private lemma tendsto_euclideanSpace_iff {α ι : Type*} [Finite ι] {l : Filter α}
    {f : α → EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ ι} :
    Filter.Tendsto f l (𝓝 y) ↔ ∀ i : ι, Filter.Tendsto (fun a ↦ f a i) l (𝓝 (y i)) := by
  cases nonempty_fintype ι
  let e := EuclideanSpace.equiv ι ℝ
  refine ⟨fun hf i ↦ tendsto_pi_nhds.mp ((e.continuous.tendsto y).comp hf) i, fun h ↦ ?_⟩
  have hpi : Filter.Tendsto (fun a ↦ e (f a)) l (𝓝 (e y)) := tendsto_pi_nhds.mpr h
  simpa only [Function.comp_def, e.symm_apply_apply] using
    (e.symm.continuous.tendsto (e y)).comp hpi

private lemma tendsto_timeInner_apply {α X T : Type*} [Finite X] [Fintype T] {l : Filter α}
    {v w : α → EuclideanSpace ℝ (X × T)} {v0 w0 : EuclideanSpace ℝ (X × T)}
    (hv : Filter.Tendsto v l (𝓝 v0)) (hw : Filter.Tendsto w l (𝓝 w0)) (x : X) :
    Filter.Tendsto (fun a ↦ timeInner (v a) (w a) x) l (𝓝 (timeInner v0 w0 x)) := by
  classical
  have hv_pt := tendsto_euclideanSpace_iff.mp hv
  have hw_pt := tendsto_euclideanSpace_iff.mp hw
  simp_rw [timeInner_apply]
  refine Finset.univ.induction_on (by simpa using tendsto_const_nhds) fun t s hts ih ↦ ?_
  simp_rw [Finset.sum_insert hts]
  exact ((hv_pt (x, t)).mul (hw_pt (x, t))).add ih

section PenaltyToAdjointStateLimit

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- Matrix-product form of `adjointStateMultiplier`. -/
theorem adjointStateMultiplier_eq_mul_toEuclideanLin (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    adjointStateMultiplier Dtt L0 P bStar dStar m =
      ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar) := by
  rw [adjointStateMultiplier_def, adjointStateWavefield_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- As $\mu \to +\infty$, `mwiWavefield` converges to `adjointStateWavefield`. -/
theorem tendsto_mwiWavefield_atTop_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiWavefield Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 (adjointStateWavefield Dtt L0 bStar m)) := by
  rw [adjointStateWavefield_def]
  exact tendsto_mwiWavefield_atTop Dtt L0 P bStar dStar m

/-- For invertible `waveMatrix Dtt L0 m`, as $\mu \to +\infty$, `wmiWavefield` converges to
`adjointStateWavefield`. -/
theorem tendsto_wmiWavefield_atTop_adjointState {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    Filter.Tendsto (fun μ : ℝ ↦ wmiWavefield Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 (adjointStateWavefield Dtt L0 bStar m)) := by
  rw [adjointStateWavefield_def]
  exact tendsto_wmiWavefield_atTop P bStar dStar hA

/-- As $\mu \to +\infty$, `mwiMultiplier` converges to `adjointStateMultiplier`. -/
theorem tendsto_mwiMultiplier_atTop_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiMultiplier Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 (adjointStateMultiplier Dtt L0 P bStar dStar m)) := by
  rw [adjointStateMultiplier_eq_mul_toEuclideanLin]
  exact tendsto_mwiMultiplier_atTop Dtt L0 P bStar dStar m

/-- For invertible `waveMatrix Dtt L0 m`, as $\mu \to +\infty$, `wmiMultiplier` converges to
`adjointStateMultiplier`. -/
theorem tendsto_wmiMultiplier_atTop_adjointState {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m)) :
    Filter.Tendsto (fun μ : ℝ ↦ wmiMultiplier Dtt L0 P bStar dStar μ m) Filter.atTop
      (𝓝 (adjointStateMultiplier Dtt L0 P bStar dStar m)) := by
  rw [adjointStateMultiplier_eq_mul_toEuclideanLin]
  exact tendsto_wmiMultiplier_atTop P bStar dStar hA

/-- **Large-penalty convergence of `mwiModelNext` to `adjointStateModelNext`** under positive
temporal illumination of `adjointStateWavefield`. -/
theorem tendsto_mwiModelNext_atTop_adjointState (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) (m : EuclideanSpace ℝ X)
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x) :
    Filter.Tendsto (fun μ : ℝ ↦ mwiModelNext Dtt L0 P bStar dStar α μ m) Filter.atTop
      (𝓝 (adjointStateModelNext Dtt L0 P bStar dStar α m)) := by
  rw [tendsto_euclideanSpace_iff]
  intro x
  let LDtt : EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T) :=
    Dtt.toEuclideanLin.toContinuousLinearMap
  have hu := tendsto_mwiWavefield_atTop_adjointState Dtt L0 P bStar dStar m
  have hv := tendsto_mwiMultiplier_atTop_adjointState Dtt L0 P bStar dStar m
  have hDu : Filter.Tendsto (fun μ : ℝ ↦ Dtt.toEuclideanLin (mwiWavefield Dtt L0 P bStar dStar μ m))
      Filter.atTop (𝓝 (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))) :=
    (LDtt.continuous.tendsto _).comp hu
  have hnum := tendsto_timeInner_apply hv hDu x
  have hden := tendsto_timeInner_apply hDu hDu x
  rw [adjointStateModelNext_apply]
  have hcoord := (tendsto_const_nhds (x := m x)).sub ((hnum.div hden (hillum x).ne').const_mul α)
  exact hcoord.congr fun μ ↦ by
    dsimp only [Pi.div_apply]
    rw [mwiModelNext_def, fwiModelUpdate_apply]

/-- **Large-penalty convergence of `wmiModelNext` to `adjointStateModelNext`** for invertible
`waveMatrix Dtt L0 m` and positive temporal illumination of `adjointStateWavefield`. -/
theorem tendsto_wmiModelNext_atTop_adjointState {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {m : EuclideanSpace ℝ X} (hA : IsUnit (waveMatrix Dtt L0 m))
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
        (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x) :
    Filter.Tendsto (fun μ : ℝ ↦ wmiModelNext Dtt L0 P bStar dStar α μ m) Filter.atTop
      (𝓝 (adjointStateModelNext Dtt L0 P bStar dStar α m)) := by
  refine (tendsto_mwiModelNext_atTop_adjointState Dtt L0 P bStar dStar α m hillum).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact (wmiModelNext_eq_mwiModelNext P bStar dStar α hμ hA).symm

end PenaltyToAdjointStateLimit

/-! ### 2. Split Gauss–Newton Adjoint Approximation ↔ Standard Adjoint-State FWI -/

section SplitGaussNewtonToAdjointState

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- Data residual `fwiDataResidual` expressed via `adjointStateWavefield`. -/
theorem fwiDataResidual_eq_sub_adjointStateWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) :
    fwiDataResidual Dtt L0 P bStar dStar m =
      dStar - P.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m) := by
  rw [fwiDataResidual_def, scatteringMatrix_def, adjointStateWavefield_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Migration / adjoint scattering identity**: back-propagating `fwiDataResidual` through
`(scatteringMatrix P (waveMatrix Dtt L0 m))ᵀ` yields `adjointStateMultiplier`. -/
theorem scatteringMatrix_transpose_fwiDataResidual_eq_adjointStateMultiplier
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (m : EuclideanSpace ℝ X) :
    (scatteringMatrix P (waveMatrix Dtt L0 m))ᵀ.toEuclideanLin
        (fwiDataResidual Dtt L0 P bStar dStar m) =
      adjointStateMultiplier Dtt L0 P bStar dStar m := by
  rw [scatteringMatrix_def, Matrix.transpose_mul, fwiDataResidual_def, scatteringMatrix_def,
    adjointStateMultiplier_eq_mul_toEuclideanLin]

/-- Scaled adjoint-operator multiplier estimate $\lambda^+ = \alpha S(A(m))^\top \delta d(m)$ in
Split Gauss–Newton. -/
noncomputable def sgnAdjointLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  α • (scatteringMatrix P (waveMatrix Dtt L0 m))ᵀ.toEuclideanLin
    (fwiDataResidual Dtt L0 P bStar dStar m)

/-- Definitional unfolding of `sgnAdjointLambda`. -/
theorem sgnAdjointLambda_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α : ℝ)
    (m : EuclideanSpace ℝ X) : sgnAdjointLambda Dtt L0 P bStar dStar α m =
      α • (scatteringMatrix P (waveMatrix Dtt L0 m))ᵀ.toEuclideanLin
        (fwiDataResidual Dtt L0 P bStar dStar m) := by rfl

/-- `sgnAdjointLambda` equals `α • adjointStateMultiplier`. -/
theorem sgnAdjointLambda_eq_smul_adjointStateMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) (m : EuclideanSpace ℝ X) :
    sgnAdjointLambda Dtt L0 P bStar dStar α m =
      α • adjointStateMultiplier Dtt L0 P bStar dStar m := by
  rw [sgnAdjointLambda_def, scatteringMatrix_transpose_fwiDataResidual_eq_adjointStateMultiplier]

/-- **Equivalence between adjoint-approximated Split Gauss–Newton and standard Lagrangian FWI**:
solving $A(m) u^+ = b^*$, estimating $\lambda^+ = \alpha S(m)^\top \delta d(m)$, and updating the
model via the least-squares constitutive update `fwiModelUpdate Dtt 1 m u^+ λ^+` produces
`adjointStateWavefield`, `α • adjointStateMultiplier`, and `adjointStateModelNext`. -/
theorem splitGaussNewton_adjoint_eq_adjointState {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) {bStar uPlus lamPlus : EuclideanSpace ℝ (X × T)}
    (dStar : EuclideanSpace ℝ D) {m mPlus : EuclideanSpace ℝ X} (α : ℝ)
    (hA : IsUnit (waveMatrix Dtt L0 m))
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin uPlus = bStar)
    (hlam : lamPlus = α • (scatteringMatrix P (waveMatrix Dtt L0 m))ᵀ.toEuclideanLin
      (fwiDataResidual Dtt L0 P bStar dStar m))
    (hm : mPlus = fwiModelUpdate Dtt 1 m uPlus lamPlus) :
    uPlus = adjointStateWavefield Dtt L0 bStar m ∧
      lamPlus = α • adjointStateMultiplier Dtt L0 P bStar dStar m ∧
      mPlus = adjointStateModelNext Dtt L0 P bStar dStar α m ∧
      IsLeast (Set.range (constitutiveMisfit Dtt m uPlus lamPlus))
        (constitutiveMisfit Dtt m uPlus lamPlus mPlus) := by
  have hdet : IsUnit (waveMatrix Dtt L0 m).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hu_eq : uPlus = adjointStateWavefield Dtt L0 bStar m := by
    rw [adjointStateWavefield_def, ← hu, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hlam_eq : lamPlus = α • adjointStateMultiplier Dtt L0 P bStar dStar m := by
    rw [hlam, scatteringMatrix_transpose_fwiDataResidual_eq_adjointStateMultiplier]
  have hm_eq : mPlus = adjointStateModelNext Dtt L0 P bStar dStar α m := by
    rw [hm, hu_eq, hlam_eq, fwiModelUpdate_smul_multiplier, one_mul, adjointStateModelNext_def]
  exact ⟨hu_eq, hlam_eq, hm_eq, hm ▸ isLeast_constitutiveMisfit Dtt m uPlus lamPlus⟩

end SplitGaussNewtonToAdjointState

/-! ### 3. Damped-LS Split Gauss–Seidel ↔ Multiplier/Wavefield Penalty and WRI -/

section DampedSplitGaussSeidelToPenalty

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

private lemma forall_tikhonovObjective_le_iff {m' n' : Type*} [Fintype m'] [DecidableEq m']
    [Fintype n'] [DecidableEq n'] (M : Matrix m' n' ℝ) (b : EuclideanSpace ℝ m') {μ : ℝ}
    (hμ : 0 < μ) (x : EuclideanSpace ℝ n') :
    (∀ y, M.tikhonovObjective b μ x ≤ M.tikhonovObjective b μ y) ↔
      x = (M.tikhonovMatrix μ).toEuclideanLin b := by
  let x0 := (M.tikhonovMatrix μ).toEuclideanLin b
  have hleast := Matrix.isLeast_tikhonovObjective M b hμ
  refine ⟨fun hmin ↦ ?_, fun hx y ↦ hx ▸ hleast.2 ⟨y, rfl⟩⟩
  have heq : M.tikhonovObjective b μ x = M.tikhonovObjective b μ x0 :=
    le_antisymm (hmin x0) (hleast.2 ⟨x, rfl⟩)
  exact (Matrix.tikhonovObjective_eq_iff M b hμ x).mp heq

/-- Tikhonov damped least-squares scattering-source update in Split Gauss–Seidel:
$\lambda^+ = (S(m)^\top S(m) + \mu I)^{-1} S(m)^\top \delta d(m)$. -/
noncomputable def sgsDampedLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  ((scatteringMatrix P (waveMatrix Dtt L0 m)).tikhonovMatrix μ).toEuclideanLin
    (fwiDataResidual Dtt L0 P bStar dStar m)

/-- Definitional unfolding of `sgsDampedLambda`. -/
theorem sgsDampedLambda_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : sgsDampedLambda Dtt L0 P bStar dStar μ m =
      ((scatteringMatrix P (waveMatrix Dtt L0 m)).tikhonovMatrix μ).toEuclideanLin
        (fwiDataResidual Dtt L0 P bStar dStar m) := by rfl

/-- Forward wavefield update $u^+ = A(m)^{-1}(b^* + \lambda^+)$ in damped Split Gauss–Seidel. -/
noncomputable def sgsDampedWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin (bStar + sgsDampedLambda Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `sgsDampedWavefield`. -/
theorem sgsDampedWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : sgsDampedWavefield Dtt L0 P bStar dStar μ m =
      (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
        (bStar + sgsDampedLambda Dtt L0 P bStar dStar μ m) := by rfl

/-- Unit-step least-squares constitutive model update in damped Split Gauss–Seidel. -/
noncomputable def sgsDampedModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt 1 m (sgsDampedWavefield Dtt L0 P bStar dStar μ m)
    (sgsDampedLambda Dtt L0 P bStar dStar μ m)

/-- Definitional unfolding of `sgsDampedModelNext`. -/
theorem sgsDampedModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) : sgsDampedModelNext Dtt L0 P bStar dStar μ m =
      fwiModelUpdate Dtt 1 m (sgsDampedWavefield Dtt L0 P bStar dStar μ m)
        (sgsDampedLambda Dtt L0 P bStar dStar μ m) := by rfl

/-- For `0 < μ`, `sgsDampedLambda` attains `IsLeast` of `Matrix.tikhonovObjective` for
`scatteringMatrix P (waveMatrix Dtt L0 m)` and `fwiDataResidual`. -/
theorem isLeast_tikhonovObjective_sgsDampedLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    let S := scatteringMatrix P (waveMatrix Dtt L0 m)
    let δd := fwiDataResidual Dtt L0 P bStar dStar m
    IsLeast (Set.range (S.tikhonovObjective δd μ))
      (S.tikhonovObjective δd μ (sgsDampedLambda Dtt L0 P bStar dStar μ m)) := by
  intro S δd; rw [sgsDampedLambda_def]; exact Matrix.isLeast_tikhonovObjective S δd hμ

/-- **Unique global minimization of the damped Split Gauss–Seidel multiplier subproblem** for
`0 < μ`. -/
theorem forall_tikhonovObjective_le_iff_eq_sgsDampedLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (lam : EuclideanSpace ℝ (X × T)) :
    (∀ y, (scatteringMatrix P (waveMatrix Dtt L0 m)).tikhonovObjective
        (fwiDataResidual Dtt L0 P bStar dStar m) μ lam ≤
      (scatteringMatrix P (waveMatrix Dtt L0 m)).tikhonovObjective
        (fwiDataResidual Dtt L0 P bStar dStar m) μ y) ↔
      lam = sgsDampedLambda Dtt L0 P bStar dStar μ m := by
  rw [sgsDampedLambda_def]
  exact forall_tikhonovObjective_le_iff _ _ hμ lam

/-- **Exact identity between `sgsDampedLambda` and `mwiScaledLambda`** for `0 < μ`. -/
theorem sgsDampedLambda_eq_mwiScaledLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    sgsDampedLambda Dtt L0 P bStar dStar μ m = mwiScaledLambda Dtt L0 P bStar dStar μ m := by
  rw [sgsDampedLambda_def, mwiScaledLambda_eq_tikhonovMatrix Dtt L0 P bStar dStar hμ m,
    fwiDataResidual_def, scatteringMatrix_def]

/-- For `0 < μ`, `sgsDampedLambda` equals `μ⁻¹ • mwiMultiplier`. -/
theorem sgsDampedLambda_eq_inv_smul_mwiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    sgsDampedLambda Dtt L0 P bStar dStar μ m = μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m := by
  rw [sgsDampedLambda_eq_mwiScaledLambda Dtt L0 P bStar dStar hμ m,
    mwiScaledLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `sgsDampedLambda` equals
`μ⁻¹ • wmiMultiplier`. -/
theorem sgsDampedLambda_eq_inv_smul_wmiMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    sgsDampedLambda Dtt L0 P bStar dStar μ m = μ⁻¹ • wmiMultiplier Dtt L0 P bStar dStar μ m := by
  rw [sgsDampedLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m,
    wmiMultiplier_eq_mwiMultiplier P bStar dStar hμ hA]

/-- For `0 < μ`, `sgsDampedWavefield` coincides with `mwiScaledWavefield` and `mwiWavefield`. -/
theorem sgsDampedWavefield_eq_mwiWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    sgsDampedWavefield Dtt L0 P bStar dStar μ m = mwiScaledWavefield Dtt L0 P bStar dStar μ m ∧
      sgsDampedWavefield Dtt L0 P bStar dStar μ m = mwiWavefield Dtt L0 P bStar dStar μ m := by
  have h1 : sgsDampedWavefield Dtt L0 P bStar dStar μ m =
      mwiScaledWavefield Dtt L0 P bStar dStar μ m := by
    rw [sgsDampedWavefield_def, mwiScaledWavefield_def,
      sgsDampedLambda_eq_mwiScaledLambda Dtt L0 P bStar dStar hμ m]
  exact ⟨h1, h1.trans (mwiScaledWavefield_eq_mwiWavefield Dtt L0 P bStar dStar hμ m)⟩

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `sgsDampedWavefield` equals `wmiWavefield`. -/
theorem sgsDampedWavefield_eq_wmiWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    sgsDampedWavefield Dtt L0 P bStar dStar μ m = wmiWavefield Dtt L0 P bStar dStar μ m :=
  (sgsDampedWavefield_eq_mwiWavefield Dtt L0 P bStar dStar hμ m).1.trans
    (mwiScaledWavefield_eq_wmiWavefield P bStar dStar hμ hA)

/-- For `0 < μ`, `sgsDampedModelNext` coincides with `mwiScaledModelNext` and
`mwiModelNext ... μ⁻¹ μ m`. -/
theorem sgsDampedModelNext_eq_mwiModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) :
    sgsDampedModelNext Dtt L0 P bStar dStar μ m = mwiScaledModelNext Dtt L0 P bStar dStar μ m ∧
      sgsDampedModelNext Dtt L0 P bStar dStar μ m =
        mwiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m := by
  have h1 : sgsDampedModelNext Dtt L0 P bStar dStar μ m =
      mwiScaledModelNext Dtt L0 P bStar dStar μ m := by
    rw [sgsDampedModelNext_def, mwiScaledModelNext_def,
      (sgsDampedWavefield_eq_mwiWavefield Dtt L0 P bStar dStar hμ m).1,
      sgsDampedLambda_eq_mwiScaledLambda Dtt L0 P bStar dStar hμ m]
  exact ⟨h1, h1.trans (mwiScaledModelNext_eq_mwiModelNext Dtt L0 P bStar dStar hμ m)⟩

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `sgsDampedModelNext` equals
`wmiModelNext ... μ⁻¹ μ m`. -/
theorem sgsDampedModelNext_eq_wmiModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    sgsDampedModelNext Dtt L0 P bStar dStar μ m = wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m :=
  (sgsDampedModelNext_eq_mwiModelNext Dtt L0 P bStar dStar hμ m).1.trans
    (mwiScaledModelNext_eq_wmiModelNext P bStar dStar hμ hA)

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `(sgsDampedWavefield, sgsDampedModelNext)`
satisfies `IsWriStep`. -/
theorem isWriStep_sgsDamped {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m)) :
    IsWriStep Dtt L0 P bStar dStar μ m (sgsDampedWavefield Dtt L0 P bStar dStar μ m)
      (sgsDampedModelNext Dtt L0 P bStar dStar μ m) := by
  rw [sgsDampedWavefield_eq_wmiWavefield P bStar dStar hμ hA,
    sgsDampedModelNext_eq_wmiModelNext P bStar dStar hμ hA]
  exact isWriStep_wmiWavefield_wmiModelNext P bStar dStar hμ hA

/-- **Five-way unification of damped Split Gauss–Seidel, scaled MWI, MWI, WMI, and WRI** at
$\alpha = \mu^{-1}$ under positive temporal illumination. -/
theorem sgsDamped_penalty_wri_tfae {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
        (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m)) x)
    (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X) :
    List.TFAE [
      uPlus = sgsDampedWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = sgsDampedModelNext Dtt L0 P bStar dStar μ m,
      uPlus = mwiScaledWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = mwiScaledModelNext Dtt L0 P bStar dStar μ m,
      uPlus = mwiWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = mwiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m,
      uPlus = wmiWavefield Dtt L0 P bStar dStar μ m ∧
        mPlus = wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m,
      IsWriStep Dtt L0 P bStar dStar μ m uPlus mPlus] := by
  tfae_have 1 ↔ 4 := by
    rw [sgsDampedWavefield_eq_wmiWavefield P bStar dStar hμ hA,
      sgsDampedModelNext_eq_wmiModelNext P bStar dStar hμ hA]
  tfae_have 2 ↔ 4 := by
    rw [mwiScaledWavefield_eq_wmiWavefield P bStar dStar hμ hA,
      mwiScaledModelNext_eq_wmiModelNext P bStar dStar hμ hA]
  tfae_have 3 ↔ 4 := by
    rw [wmiWavefield_eq_mwiWavefield P bStar dStar hμ hA,
      wmiModelNext_eq_mwiModelNext P bStar dStar μ⁻¹ hμ hA]
  tfae_have 5 ↔ 4 := isWriStep_iff_eq_wmiWavefield_wmiModelNext P bStar dStar hμ hA hillum uPlus
    mPlus
  tfae_finish

end DampedSplitGaussSeidelToPenalty

/-! ### 4. Damped-LS Four-Step Error Iteration ↔ MOALM and IR-WRI -/

section DampedErrorIterationToAL

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- Tikhonov damped least-squares scattering-source update in the four-step error iteration:
$\lambda^+ = (S(m)^\top S(m) + \mu I)^{-1} S(m)^\top (\delta d(m) + S(m) \varepsilon)$. -/
noncomputable def errorDampedLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  ((scatteringMatrix P (waveMatrix Dtt L0 m)).tikhonovMatrix μ).toEuclideanLin
    (fwiDataResidual Dtt L0 P bStar dStar m +
      (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps)

/-- Definitional unfolding of `errorDampedLambda`. -/
theorem errorDampedLambda_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) :
    errorDampedLambda Dtt L0 P bStar dStar μ m eps =
      ((scatteringMatrix P (waveMatrix Dtt L0 m)).tikhonovMatrix μ).toEuclideanLin
        (fwiDataResidual Dtt L0 P bStar dStar m +
          (scatteringMatrix P (waveMatrix Dtt L0 m)).toEuclideanLin eps) := by rfl

/-- Forward wavefield update $u^+ = A(m)^{-1}(b^* + \lambda^+ - \varepsilon)$ in the damped
four-step error iteration. -/
noncomputable def errorDampedWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) :
    EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
    (bStar + errorDampedLambda Dtt L0 P bStar dStar μ m eps - eps)

/-- Definitional unfolding of `errorDampedWavefield`. -/
theorem errorDampedWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) :
    errorDampedWavefield Dtt L0 P bStar dStar μ m eps =
      (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
        (bStar + errorDampedLambda Dtt L0 P bStar dStar μ m eps - eps) := by rfl

/-- Unit-step least-squares constitutive model update in the damped four-step error iteration. -/
noncomputable def errorDampedModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt 1 m (errorDampedWavefield Dtt L0 P bStar dStar μ m eps)
    (errorDampedLambda Dtt L0 P bStar dStar μ m eps)

/-- Definitional unfolding of `errorDampedModelNext`. -/
theorem errorDampedModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) :
    errorDampedModelNext Dtt L0 P bStar dStar μ m eps =
      fwiModelUpdate Dtt 1 m (errorDampedWavefield Dtt L0 P bStar dStar μ m eps)
        (errorDampedLambda Dtt L0 P bStar dStar μ m eps) := by rfl

/-- Scattering-source error update $\varepsilon^+ = \varepsilon + A(m^+) u^+ - b^*$ in the damped
four-step error iteration. -/
noncomputable def errorDampedNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  eps + (waveMatrix Dtt L0 (errorDampedModelNext Dtt L0 P bStar dStar μ m eps)).toEuclideanLin
    (errorDampedWavefield Dtt L0 P bStar dStar μ m eps) - bStar

/-- Definitional unfolding of `errorDampedNext`. -/
theorem errorDampedNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) :
    errorDampedNext Dtt L0 P bStar dStar μ m eps =
      eps + (waveMatrix Dtt L0 (errorDampedModelNext Dtt L0 P bStar dStar μ m eps)).toEuclideanLin
        (errorDampedWavefield Dtt L0 P bStar dStar μ m eps) - bStar := by rfl

/-- At zero scattering error (`eps = 0`), `errorDampedLambda` reduces to `sgsDampedLambda`. -/
@[simp, grind =] theorem errorDampedLambda_zero_error (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    errorDampedLambda Dtt L0 P bStar dStar μ m 0 = sgsDampedLambda Dtt L0 P bStar dStar μ m := by
  rw [errorDampedLambda_def, sgsDampedLambda_def, map_zero, add_zero]

/-- At zero scattering error (`eps = 0`), `errorDampedWavefield` reduces to `sgsDampedWavefield`. -/
@[simp, grind =] theorem errorDampedWavefield_zero_error (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    errorDampedWavefield Dtt L0 P bStar dStar μ m 0 =
      sgsDampedWavefield Dtt L0 P bStar dStar μ m := by
  rw [errorDampedWavefield_def, sgsDampedWavefield_def, errorDampedLambda_zero_error, sub_zero]

/-- At zero scattering error (`eps = 0`), `errorDampedModelNext` reduces to `sgsDampedModelNext`. -/
@[simp, grind =] theorem errorDampedModelNext_zero_error (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    errorDampedModelNext Dtt L0 P bStar dStar μ m 0 =
      sgsDampedModelNext Dtt L0 P bStar dStar μ m := by
  rw [errorDampedModelNext_def, sgsDampedModelNext_def, errorDampedWavefield_zero_error,
    errorDampedLambda_zero_error]

/-- For `0 < μ`, `errorDampedLambda` attains `IsLeast` of `Matrix.tikhonovObjective` for
`scatteringMatrix P (waveMatrix Dtt L0 m)` and `δd(m) + S(m) eps`. -/
theorem isLeast_tikhonovObjective_errorDampedLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (eps : EuclideanSpace ℝ (X × T)) :
    let S := scatteringMatrix P (waveMatrix Dtt L0 m)
    let rhs := fwiDataResidual Dtt L0 P bStar dStar m + S.toEuclideanLin eps
    IsLeast (Set.range (S.tikhonovObjective rhs μ))
      (S.tikhonovObjective rhs μ (errorDampedLambda Dtt L0 P bStar dStar μ m eps)) := by
  intro S rhs; rw [errorDampedLambda_def]; exact Matrix.isLeast_tikhonovObjective S rhs hμ

/-- **Unique global minimization of the damped four-step error multiplier subproblem** for
`0 < μ`. -/
theorem forall_tikhonovObjective_le_iff_eq_errorDampedLambda (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (eps lam : EuclideanSpace ℝ (X × T)) :
    let S := scatteringMatrix P (waveMatrix Dtt L0 m)
    let rhs := fwiDataResidual Dtt L0 P bStar dStar m + S.toEuclideanLin eps
    (∀ y, S.tikhonovObjective rhs μ lam ≤ S.tikhonovObjective rhs μ y) ↔
      lam = errorDampedLambda Dtt L0 P bStar dStar μ m eps := by
  intro S rhs; rw [errorDampedLambda_def]; exact forall_tikhonovObjective_le_iff S rhs hμ lam

/-- For `0 < μ`, under $\varepsilon = \mu^{-1} w$, `errorDampedLambda` equals
`μ⁻¹ • moalmMultiplier`. -/
theorem errorDampedLambda_eq_inv_smul_moalmMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    errorDampedLambda Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      μ⁻¹ • moalmMultiplier Dtt L0 P bStar dStar μ m w := by
  have hd := (dampedLS_errorRefined_eq_augmentedLagrangian Dtt L0 P bStar dStar m w hμ).2.2.1
  rw [errorDampedLambda_def, moalmMultiplier_def]; exact hd

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, under $\varepsilon = \mu^{-1} w$,
`errorDampedLambda` equals `μ⁻¹ • irwriMultiplier`. -/
theorem errorDampedLambda_eq_inv_smul_irwriMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    errorDampedLambda Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      μ⁻¹ • irwriMultiplier Dtt L0 P bStar dStar μ m w := by
  rw [errorDampedLambda_eq_inv_smul_moalmMultiplier Dtt L0 P bStar dStar hμ m w,
    irwriMultiplier_eq_moalmMultiplier P bStar dStar hμ hA w]

/-- For `0 < μ`, under $\varepsilon = \mu^{-1} w$, `errorDampedWavefield` equals `moalmWavefield`.
-/
theorem errorDampedWavefield_eq_moalmWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      moalmWavefield Dtt L0 P bStar dStar μ m w := by
  rw [errorDampedWavefield_def, moalmWavefield_def,
    errorDampedLambda_eq_inv_smul_moalmMultiplier Dtt L0 P bStar dStar hμ m w]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, under $\varepsilon = \mu^{-1} w$,
`errorDampedWavefield` equals `irwriWavefield`. -/
theorem errorDampedWavefield_eq_irwriWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      irwriWavefield Dtt L0 P bStar dStar μ m w := by
  rw [errorDampedWavefield_eq_moalmWavefield Dtt L0 P bStar dStar hμ m w,
    irwriWavefield_eq_moalmWavefield P bStar dStar hμ hA w]

/-- For `0 < μ`, under $\varepsilon = \mu^{-1} w$, `errorDampedModelNext` equals
`moalmModelNext ... μ⁻¹ μ m w`. -/
theorem errorDampedModelNext_eq_moalmModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      moalmModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w := by
  rw [errorDampedModelNext_def, moalmModelNext_def,
    errorDampedWavefield_eq_moalmWavefield Dtt L0 P bStar dStar hμ m w,
    errorDampedLambda_eq_inv_smul_moalmMultiplier Dtt L0 P bStar dStar hμ m w,
    fwiModelUpdate_smul_multiplier, one_mul]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, under $\varepsilon = \mu^{-1} w$,
`errorDampedModelNext` equals `irwriModelNext ... μ⁻¹ μ m w`. -/
theorem errorDampedModelNext_eq_irwriModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w := by
  rw [errorDampedModelNext_eq_moalmModelNext Dtt L0 P bStar dStar hμ m w,
    irwriModelNext_eq_moalmModelNext P bStar dStar μ⁻¹ hμ hA w]

/-- For `0 < μ`, under $\varepsilon = \mu^{-1} w$, `errorDampedNext` equals
`μ⁻¹ • moalmDualNext ... μ⁻¹ μ m w`. -/
theorem errorDampedNext_eq_inv_smul_moalmDualNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      μ⁻¹ • moalmDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w := by
  rw [errorDampedNext_def, moalmDualNext_def, alDualUpdate_def,
    errorDampedModelNext_eq_moalmModelNext Dtt L0 P bStar dStar hμ m w,
    errorDampedWavefield_eq_moalmWavefield Dtt L0 P bStar dStar hμ m w,
    smul_add, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, add_sub_assoc]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, under $\varepsilon = \mu^{-1} w$,
`errorDampedNext` equals `μ⁻¹ • irwriDualNext ... μ⁻¹ μ m w`. -/
theorem errorDampedNext_eq_inv_smul_irwriDualNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
      μ⁻¹ • irwriDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w := by
  rw [errorDampedNext_eq_inv_smul_moalmDualNext Dtt L0 P bStar dStar hμ m w,
    irwriDualNext_eq_moalmDualNext P bStar dStar μ⁻¹ hμ hA w]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, the damped four-step error update at
$\varepsilon = \mu^{-1} w$ satisfies `IsAdmmIrwriStep`. -/
theorem isAdmmIrwriStep_errorDamped {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w
      (errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w))
      (errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w))
      (μ • errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w)) := by
  rw [errorDampedWavefield_eq_irwriWavefield P bStar dStar hμ hA w,
    errorDampedModelNext_eq_irwriModelNext P bStar dStar hμ hA w,
    errorDampedNext_eq_inv_smul_irwriDualNext P bStar dStar hμ hA w,
    smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  exact isAdmmIrwriStep_irwriWavefield_irwriModelNext_irwriDualNext P bStar dStar hμ hA w

/-- Multi-step $\mathbb{N}$-indexed trajectory `(mErrSeq, epsSeq)` of the damped four-step error
iteration. -/
def IsErrorDampedTrajectory (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (mErrSeq : ℕ → EuclideanSpace ℝ X) (epsSeq : ℕ → EuclideanSpace ℝ (X × T)) : Prop :=
  ∀ k : ℕ, mErrSeq (k + 1) = errorDampedModelNext Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k) ∧
    epsSeq (k + 1) = errorDampedNext Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k)

/-- Definitional unfolding of `IsErrorDampedTrajectory`. -/
theorem isErrorDampedTrajectory_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (mErrSeq : ℕ → EuclideanSpace ℝ X) (epsSeq : ℕ → EuclideanSpace ℝ (X × T)) :
    IsErrorDampedTrajectory Dtt L0 P bStar dStar μ mErrSeq epsSeq =
      (∀ k : ℕ,
        mErrSeq (k + 1) = errorDampedModelNext Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k) ∧
          epsSeq (k + 1) = errorDampedNext Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k)) := by rfl

/-- Equivalence characterization of `IsErrorDampedTrajectory`. -/
@[simp, grind =] theorem isErrorDampedTrajectory_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {μ : ℝ} {mErrSeq : ℕ → EuclideanSpace ℝ X} {epsSeq : ℕ → EuclideanSpace ℝ (X × T)} :
    IsErrorDampedTrajectory Dtt L0 P bStar dStar μ mErrSeq epsSeq ↔
      ∀ k : ℕ,
        mErrSeq (k + 1) = errorDampedModelNext Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k) ∧
          epsSeq (k + 1) = errorDampedNext Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k) := Iff.rfl

/-- Multi-step $\mathbb{N}$-indexed trajectory `(mSeq, wSeq)` of MOALM at step length `α`. -/
def IsMoalmTrajectory (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (mSeq : ℕ → EuclideanSpace ℝ X) (wSeq : ℕ → EuclideanSpace ℝ (X × T)) : Prop :=
  ∀ k : ℕ, mSeq (k + 1) = moalmModelNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) ∧
    wSeq (k + 1) = moalmDualNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k)

/-- Definitional unfolding of `IsMoalmTrajectory`. -/
theorem isMoalmTrajectory_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (mSeq : ℕ → EuclideanSpace ℝ X) (wSeq : ℕ → EuclideanSpace ℝ (X × T)) :
    IsMoalmTrajectory Dtt L0 P bStar dStar α μ mSeq wSeq =
      (∀ k : ℕ, mSeq (k + 1) = moalmModelNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) ∧
        wSeq (k + 1) = moalmDualNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k)) := by rfl

/-- Equivalence characterization of `IsMoalmTrajectory`. -/
@[simp, grind =] theorem isMoalmTrajectory_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {α μ : ℝ} {mSeq : ℕ → EuclideanSpace ℝ X} {wSeq : ℕ → EuclideanSpace ℝ (X × T)} :
    IsMoalmTrajectory Dtt L0 P bStar dStar α μ mSeq wSeq ↔
      ∀ k : ℕ, mSeq (k + 1) = moalmModelNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) ∧
        wSeq (k + 1) = moalmDualNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) := Iff.rfl

/-- Multi-step $\mathbb{N}$-indexed trajectory `(mSeq, wSeq)` of IR-WRI at step length `α`. -/
def IsIrwriTrajectory (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (mSeq : ℕ → EuclideanSpace ℝ X) (wSeq : ℕ → EuclideanSpace ℝ (X × T)) : Prop :=
  ∀ k : ℕ, mSeq (k + 1) = irwriModelNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) ∧
    wSeq (k + 1) = irwriDualNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k)

/-- Definitional unfolding of `IsIrwriTrajectory`. -/
theorem isIrwriTrajectory_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (mSeq : ℕ → EuclideanSpace ℝ X) (wSeq : ℕ → EuclideanSpace ℝ (X × T)) :
    IsIrwriTrajectory Dtt L0 P bStar dStar α μ mSeq wSeq =
      (∀ k : ℕ, mSeq (k + 1) = irwriModelNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) ∧
        wSeq (k + 1) = irwriDualNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k)) := by rfl

/-- Equivalence characterization of `IsIrwriTrajectory`. -/
@[simp, grind =] theorem isIrwriTrajectory_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {α μ : ℝ} {mSeq : ℕ → EuclideanSpace ℝ X} {wSeq : ℕ → EuclideanSpace ℝ (X × T)} :
    IsIrwriTrajectory Dtt L0 P bStar dStar α μ mSeq wSeq ↔
      ∀ k : ℕ, mSeq (k + 1) = irwriModelNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) ∧
        wSeq (k + 1) = irwriDualNext Dtt L0 P bStar dStar α μ (mSeq k) (wSeq k) := Iff.rfl

/-- **Multi-step $\mathbb{N}$-indexed trajectory equivalence** between the damped four-step error
iteration, MOALM ($\alpha = \mu^{-1}$), and IR-WRI ($\alpha = \mu^{-1}$) initialized with
`mErrSeq 0 = mSeq 0` and `epsSeq 0 = μ⁻¹ • wSeq 0`. -/
theorem errorDamped_trajectory_eq_moalm_and_irwri {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {μ : ℝ} {mSeq mIrwriSeq mErrSeq : ℕ → EuclideanSpace ℝ X}
    {wSeq wIrwriSeq epsSeq : ℕ → EuclideanSpace ℝ (X × T)}
    (hμ : 0 < μ)
    (hmoalm : IsMoalmTrajectory Dtt L0 P bStar dStar μ⁻¹ μ mSeq wSeq)
    (hirwri : IsIrwriTrajectory Dtt L0 P bStar dStar μ⁻¹ μ mIrwriSeq wIrwriSeq)
    (herr : IsErrorDampedTrajectory Dtt L0 P bStar dStar μ mErrSeq epsSeq)
    (hA : ∀ k : ℕ, IsUnit (waveMatrix Dtt L0 (mSeq k)))
    (hm_irwri0 : mIrwriSeq 0 = mSeq 0) (hw_irwri0 : wIrwriSeq 0 = wSeq 0)
    (hm_err0 : mErrSeq 0 = mSeq 0) (heps0 : epsSeq 0 = μ⁻¹ • wSeq 0) :
    ∀ k : ℕ, mErrSeq k = mSeq k ∧ mIrwriSeq k = mSeq k ∧
      epsSeq k = μ⁻¹ • wSeq k ∧ wIrwriSeq k = wSeq k ∧
      errorDampedWavefield Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k) =
        irwriWavefield Dtt L0 P bStar dStar μ (mSeq k) (wSeq k) ∧
      errorDampedLambda Dtt L0 P bStar dStar μ (mErrSeq k) (epsSeq k) =
        μ⁻¹ • irwriMultiplier Dtt L0 P bStar dStar μ (mSeq k) (wSeq k) := by
  have hstate : ∀ k : ℕ, mErrSeq k = mSeq k ∧ mIrwriSeq k = mSeq k ∧
      epsSeq k = μ⁻¹ • wSeq k ∧ wIrwriSeq k = wSeq k := by
    intro k; induction k with
    | zero => exact ⟨hm_err0, hm_irwri0, heps0, hw_irwri0⟩
    | succ k ih =>
      rcases ih with ⟨hmE, hmI, heps, hwI⟩
      obtain ⟨hmM1, hwM1⟩ := hmoalm k
      obtain ⟨hmI1, hwI1⟩ := hirwri k
      obtain ⟨hmE1, heps1⟩ := herr k
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmE1, hmE, heps, errorDampedModelNext_eq_moalmModelNext Dtt L0 P bStar dStar hμ, hmM1]
      · rw [hmI1, hmI, hwI, irwriModelNext_eq_moalmModelNext P bStar dStar μ⁻¹ hμ (hA k), hmM1]
      · rw [heps1, hmE, heps, errorDampedNext_eq_inv_smul_moalmDualNext Dtt L0 P bStar dStar hμ,
          hwM1]
      · rw [hwI1, hmI, hwI, irwriDualNext_eq_moalmDualNext P bStar dStar μ⁻¹ hμ (hA k), hwM1]
  intro k
  rcases hstate k with ⟨hmE, hmI, heps, hwI⟩
  refine ⟨hmE, hmI, heps, hwI, ?_, ?_⟩
  · rw [hmE, heps, errorDampedWavefield_eq_irwriWavefield P bStar dStar hμ (hA k)]
  · rw [hmE, heps, errorDampedLambda_eq_inv_smul_irwriMultiplier P bStar dStar hμ (hA k)]

/-! ### 5. Complete Figure 1 Unification and Joint Causal 1D Wave Benchmark -/

/-- **Complete single-step unification theorem across all three Figure 1 branches** under
`0 < μ` and `IsUnit (waveMatrix Dtt L0 m)`. -/
theorem figure1_scattering_lagrangian_unification {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    (sgnAdjointLambda Dtt L0 P bStar dStar α m =
        α • adjointStateMultiplier Dtt L0 P bStar dStar m ∧
      fwiModelUpdate Dtt 1 m (adjointStateWavefield Dtt L0 bStar m)
          (sgnAdjointLambda Dtt L0 P bStar dStar α m) =
        adjointStateModelNext Dtt L0 P bStar dStar α m) ∧
    (sgsDampedLambda Dtt L0 P bStar dStar μ m = mwiScaledLambda Dtt L0 P bStar dStar μ m ∧
      sgsDampedLambda Dtt L0 P bStar dStar μ m = μ⁻¹ • mwiMultiplier Dtt L0 P bStar dStar μ m ∧
      sgsDampedWavefield Dtt L0 P bStar dStar μ m = wmiWavefield Dtt L0 P bStar dStar μ m ∧
      sgsDampedModelNext Dtt L0 P bStar dStar μ m = wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m ∧
      IsWriStep Dtt L0 P bStar dStar μ m (sgsDampedWavefield Dtt L0 P bStar dStar μ m)
        (sgsDampedModelNext Dtt L0 P bStar dStar μ m)) ∧
    (errorDampedLambda Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
        μ⁻¹ • moalmMultiplier Dtt L0 P bStar dStar μ m w ∧
      errorDampedLambda Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
        μ⁻¹ • irwriMultiplier Dtt L0 P bStar dStar μ m w ∧
      errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
        irwriWavefield Dtt L0 P bStar dStar μ m w ∧
      errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
        irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
      errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
        μ⁻¹ • irwriDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
      IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w
        (errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w))
        (errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w))
        (μ • errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w))) := by
  refine ⟨⟨sgnAdjointLambda_eq_smul_adjointStateMultiplier Dtt L0 P bStar dStar α m, ?_⟩,
    ⟨sgsDampedLambda_eq_mwiScaledLambda Dtt L0 P bStar dStar hμ m,
      sgsDampedLambda_eq_inv_smul_mwiMultiplier Dtt L0 P bStar dStar hμ m,
      sgsDampedWavefield_eq_wmiWavefield P bStar dStar hμ hA,
      sgsDampedModelNext_eq_wmiModelNext P bStar dStar hμ hA,
      isWriStep_sgsDamped P bStar dStar hμ hA⟩,
    ⟨errorDampedLambda_eq_inv_smul_moalmMultiplier Dtt L0 P bStar dStar hμ m w,
      errorDampedLambda_eq_inv_smul_irwriMultiplier P bStar dStar hμ hA w,
      errorDampedWavefield_eq_irwriWavefield P bStar dStar hμ hA w,
      errorDampedModelNext_eq_irwriModelNext P bStar dStar hμ hA w,
      errorDampedNext_eq_inv_smul_irwriDualNext P bStar dStar hμ hA w,
      isAdmmIrwriStep_errorDamped P bStar dStar hμ hA w⟩⟩
  rw [sgnAdjointLambda_eq_smul_adjointStateMultiplier, fwiModelUpdate_smul_multiplier, one_mul,
    adjointStateModelNext_def]

end DampedErrorIterationToAL

section JointCausalUnificationBenchmark

/-- **Joint multi-grid heterogeneous causal 1D acoustic wave unification benchmark**: on the
concrete 2-grid-point, 2-time-step causal wave discretization `causalWaveMatrix 2 2 1 1` with
sparse 1-receiver sampling, there exist strictly positive heterogeneous background and true models
`m ≠ mStar`, physical source `bStar`, true wavefield `uStar`, nonzero prior multiplier `w ≠ 0`,
receiver map `loc`, data `dStar`, and penalty `μ > 0` simultaneously satisfying `IsFwiSolution`,
`IsLippmannSchwingerPair`, `fwiDataResidual ≠ 0`, nonzero adjoint-state, penalty, and AL
multipliers, strictly positive temporal illumination across all three wavefields
(`adjointStateWavefield`, `wmiWavefield`, `irwriWavefield`), and all cross-section unification
identities. -/
theorem exists_joint_causal_fwi_unification_benchmark :
    ∃ (m mStar : EuclideanSpace ℝ (Fin 2))
      (bStar uStar w : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (loc : Fin 1 → Fin 2) (dStar : EuclideanSpace ℝ (Fin 1 × Fin 2)) (μ : ℝ),
      let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
      let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
      let P := receiverSamplingMatrix (T := Fin 2) loc
      0 < μ ∧ m 0 ≠ m 1 ∧ mStar 0 ≠ mStar 1 ∧ m ≠ mStar ∧
        (∀ x, 0 < m x) ∧ (∀ x, 0 < mStar x) ∧ w ≠ 0 ∧
        IsUnit (waveMatrix Dtt L0 m) ∧ IsUnit (waveMatrix Dtt L0 mStar) ∧
        IsFwiSolution Dtt L0 P bStar dStar mStar uStar ∧
        IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar ∧
        fwiDataResidual Dtt L0 P bStar dStar m ≠ 0 ∧
        adjointStateMultiplier Dtt L0 P bStar dStar m ≠ 0 ∧
        mwiMultiplier Dtt L0 P bStar dStar μ m ≠ 0 ∧
        moalmMultiplier Dtt L0 P bStar dStar μ m w ≠ 0 ∧
        (∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m))
          (Dtt.toEuclideanLin (adjointStateWavefield Dtt L0 bStar m)) x) ∧
        (∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
          (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m)) x) ∧
        (∀ x : Fin 2,
          0 < timeInner (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w))
            (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w)) x) ∧
        fwiModelUpdate Dtt 1 m (adjointStateWavefield Dtt L0 bStar m)
            (sgnAdjointLambda Dtt L0 P bStar dStar μ⁻¹ m) =
          adjointStateModelNext Dtt L0 P bStar dStar μ⁻¹ m ∧
        (sgsDampedWavefield Dtt L0 P bStar dStar μ m = wmiWavefield Dtt L0 P bStar dStar μ m ∧
          sgsDampedModelNext Dtt L0 P bStar dStar μ m =
            wmiModelNext Dtt L0 P bStar dStar μ⁻¹ μ m ∧
          IsWriStep Dtt L0 P bStar dStar μ m (sgsDampedWavefield Dtt L0 P bStar dStar μ m)
            (sgsDampedModelNext Dtt L0 P bStar dStar μ m)) ∧
        (errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
            irwriWavefield Dtt L0 P bStar dStar μ m w ∧
          errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
            irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
          errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w) =
            μ⁻¹ • irwriDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
          IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w
            (errorDampedWavefield Dtt L0 P bStar dStar μ m (μ⁻¹ • w))
            (errorDampedModelNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w))
            (μ • errorDampedNext Dtt L0 P bStar dStar μ m (μ⁻¹ • w))) := by
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let mStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let uStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt.2 = 0 then 1 else 0
  let loc : Fin 1 → Fin 2 := fun _ ↦ 0
  let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
  let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
  let P := receiverSamplingMatrix (T := Fin 2) loc
  have hm_pos : ∀ x : Fin 2, 0 < m x := fun x ↦ by fin_cases x <;> norm_num [m]
  have hmStar_pos : ∀ x : Fin 2, 0 < mStar x := fun x ↦ by fin_cases x <;> norm_num [mStar]
  have hA : IsUnit (waveMatrix Dtt L0 m) := by
    have hC := isUnit_causalWaveMatrix 2 2 zero_lt_one zero_lt_one fun x ↦ (hm_pos x).le
    rwa [causalWaveMatrix_def, acousticWaveMatrix_def] at hC
  have hAStar : IsUnit (waveMatrix Dtt L0 mStar) := by
    have hC := isUnit_causalWaveMatrix 2 2 zero_lt_one zero_lt_one fun x ↦ (hmStar_pos x).le
    rwa [causalWaveMatrix_def, acousticWaveMatrix_def] at hC
  let bStar := (waveMatrix Dtt L0 mStar).toEuclideanLin uStar
  let dStar := P.toEuclideanLin uStar
  have hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar := isFwiSolution_iff.mpr ⟨rfl, rfl⟩
  have hLS : IsLippmannSchwingerPair Dtt L0 P bStar dStar m mStar uStar :=
    (isFwiSolution_iff_isLippmannSchwingerPair hA).mp hsol
  let uBg := adjointStateWavefield Dtt L0 bStar m
  have huBg_eq : (waveMatrix Dtt L0 m).toEuclideanLin uBg = bStar :=
    waveMatrix_toEuclideanLin_adjointStateWavefield Dtt L0 bStar hA
  have ht0 : ∀ (m' : EuclideanSpace ℝ (Fin 2)) (u' : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      ((waveMatrix Dtt L0 m').toEuclideanLin u') (0, 0) =
        (m' 0 + 2) * u' (0, 0) - u' (1, 0) ∧
      ((waveMatrix Dtt L0 m').toEuclideanLin u') (1, 0) =
        -u' (0, 0) + (m' 1 + 2) * u' (1, 0) := by
    intro m' u'
    constructor
    · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, waveMatrix_apply, Dtt, L0,
        acousticTimeDeriv_apply, causalSecondDiff_apply, acousticSpaceLap_apply,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
      norm_num; ring
    · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, waveMatrix_apply, Dtt, L0,
        acousticTimeDeriv_apply, causalSecondDiff_apply, acousticSpaceLap_apply,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
      norm_num
  have hb00 : bStar (0, 0) = 3 := by
    change ((waveMatrix Dtt L0 mStar).toEuclideanLin uStar) (0, 0) = 3
    rw [(ht0 mStar uStar).1]; norm_num [mStar, uStar]
  have hb10 : bStar (1, 0) = 4 := by
    change ((waveMatrix Dtt L0 mStar).toEuclideanLin uStar) (1, 0) = 4
    rw [(ht0 mStar uStar).2]; norm_num [mStar, uStar]
  have heq00 : 3 * uBg (0, 0) - uBg (1, 0) = 3 := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) huBg_eq
    rw [(ht0 m uBg).1, hb00] at h; norm_num [m] at h; linarith
  have heq10 : -uBg (0, 0) + 4 * uBg (1, 0) = 4 := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (1, 0)) huBg_eq
    rw [(ht0 m uBg).2, hb10] at h; norm_num [m] at h; linarith
  have huBg00 : uBg (0, 0) = 16 / 11 := by linarith
  have huBg10 : uBg (1, 0) = 15 / 11 := by linarith
  have hDtt_t0 : ∀ (u' : EuclideanSpace ℝ (Fin 2 × Fin 2)) (x : Fin 2),
      Dtt.toEuclideanLin u' (x, 0) = u' (x, 0) := fun u' x ↦ by
    fin_cases x <;>
      simp [Dtt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  have hillum_adj : ∀ x : Fin 2,
      0 < timeInner (Dtt.toEuclideanLin uBg) (Dtt.toEuclideanLin uBg) x := fun x ↦ by
    rw [timeInner_self_pos_iff]; refine ⟨0, ?_⟩
    rw [hDtt_t0]; fin_cases x
    · change uBg (0, 0) ≠ 0; linarith
    · change uBg (1, 0) ≠ 0; linarith
  have hres00 : fwiDataResidual Dtt L0 P bStar dStar m (0, 0) = -5 / 11 := by
    rw [fwiDataResidual_eq_sub_adjointStateWavefield, PiLp.sub_apply]
    change (P.toEuclideanLin uStar) (0, 0) - (P.toEuclideanLin uBg) (0, 0) = -5 / 11
    rw [receiverSamplingMatrix_toEuclideanLin_apply, receiverSamplingMatrix_toEuclideanLin_apply]
    dsimp [loc]; rw [huBg00]; norm_num [uStar]
  have hres_ne : fwiDataResidual Dtt L0 P bStar dStar m ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 1 × Fin 2) ↦ z (0, 0)) h0
    rw [hres00, PiLp.zero_apply] at h; norm_num at h
  have hvAdj_ne : adjointStateMultiplier Dtt L0 P bStar dStar m ≠ 0 := fun hv0 ↦ by
    have hAT := waveMatrix_transpose_toEuclideanLin_adjointStateMultiplier Dtt L0 P bStar dStar hA
    rw [hv0, map_zero, ← fwiDataResidual_eq_sub_adjointStateWavefield] at hAT
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) hAT.symm
    have hPT : (Pᵀ.toEuclideanLin (fwiDataResidual Dtt L0 P bStar dStar m)) (0, 0) =
        fwiDataResidual Dtt L0 P bStar dStar m (0, 0) := by
      simp [P, loc, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hPT, hres00, PiLp.zero_apply] at h00; norm_num at h00
  let LDtt : EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    Dtt.toEuclideanLin.toContinuousLinearMap
  have hev_μ : ∀ᶠ μ : ℝ in Filter.atTop,
      0 < μ ∧ mwiMultiplier Dtt L0 P bStar dStar μ m ≠ 0 ∧
        ∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
          (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m)) x := by
    have h1 := Filter.eventually_gt_atTop (0 : ℝ)
    have h2 : ∀ᶠ μ : ℝ in Filter.atTop, mwiMultiplier Dtt L0 P bStar dStar μ m ≠ 0 :=
      (tendsto_mwiMultiplier_atTop_adjointState Dtt L0 P bStar dStar m).eventually_ne hvAdj_ne
    have hDu : Filter.Tendsto
        (fun μ : ℝ ↦ Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
        Filter.atTop (𝓝 (Dtt.toEuclideanLin uBg)) :=
      (LDtt.continuous.tendsto _).comp (tendsto_wmiWavefield_atTop_adjointState P bStar dStar hA)
    have h3 : ∀ x : Fin 2, ∀ᶠ μ : ℝ in Filter.atTop,
        0 < timeInner (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))
          (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m)) x := fun x ↦
      (tendsto_timeInner_apply hDu hDu x).eventually (lt_mem_nhds (hillum_adj x))
    filter_upwards [h1, h2, h3 0, h3 1] with μ hμpos hmv hi0 hi1
    exact ⟨hμpos, hmv, fun x ↦ by fin_cases x; exacts [hi0, hi1]⟩
  obtain ⟨μ, hμ, hmwi_ne, hillum_wmi⟩ := hev_μ.exists
  let e00 : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun xt ↦ if xt = (0, 0) then 1 else 0
  have he00_ne : e00 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z (0, 0)) h0
    simp [e00] at h
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 2) := fun n ↦ ((n : ℝ) + 1)⁻¹ • e00
  have hwSeq_tendsto : Filter.Tendsto wSeq Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_smul] using hinv.smul_const e00
  have hirwri_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ irwriWavefield Dtt L0 P bStar dStar μ m (wSeq n)) Filter.atTop
      (𝓝 (wmiWavefield Dtt L0 P bStar dStar μ m)) := by
    let LNinv := (waveNormalMatrix P (waveMatrix Dtt L0 m) μ)⁻¹.toEuclideanLin.toContinuousLinearMap
    let LAT := (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin.toContinuousLinearMap
    let c := Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar
    have harg : Filter.Tendsto (fun n : ℕ ↦ c - LAT (wSeq n)) Filter.atTop (𝓝 c) := by
      simpa only [Function.comp_def, map_zero, sub_zero] using
        tendsto_const_nhds.sub ((LAT.continuous.tendsto 0).comp hwSeq_tendsto)
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ LNinv (c - LAT (wSeq n))) Filter.atTop
        (𝓝 (wmiWavefield Dtt L0 P bStar dStar μ m)) := by
      rw [wmiWavefield_def]
      exact (LNinv.continuous.tendsto c).comp harg
    exact hcomp.congr fun n ↦ (irwriWavefield_def Dtt L0 P bStar dStar μ m (wSeq n)).symm
  have hmoalm_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ moalmMultiplier Dtt L0 P bStar dStar μ m (wSeq n)) Filter.atTop
      (𝓝 (mwiMultiplier Dtt L0 P bStar dStar μ m)) := by
    let LM := ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ *
      (dataSchurMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin.toContinuousLinearMap
    let LS := (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin.toContinuousLinearMap
    let r0 := dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar
    have harg : Filter.Tendsto (fun n : ℕ ↦ r0 + μ⁻¹ • LS (wSeq n)) Filter.atTop (𝓝 r0) := by
      simpa only [Function.comp_def, map_zero, smul_zero, add_zero] using
        tendsto_const_nhds.add (((LS.continuous.tendsto 0).comp hwSeq_tendsto).const_smul μ⁻¹)
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ LM (r0 + μ⁻¹ • LS (wSeq n))) Filter.atTop
        (𝓝 (mwiMultiplier Dtt L0 P bStar dStar μ m)) := by
      rw [mwiMultiplier_def]
      exact (LM.continuous.tendsto r0).comp harg
    exact hcomp.congr fun n ↦ (moalmMultiplier_def Dtt L0 P bStar dStar μ m (wSeq n)).symm
  have hev_n : ∀ᶠ n : ℕ in Filter.atTop,
      wSeq n ≠ 0 ∧ moalmMultiplier Dtt L0 P bStar dStar μ m (wSeq n) ≠ 0 ∧
        ∀ x : Fin 2,
          0 < timeInner (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m (wSeq n)))
            (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m (wSeq n))) x := by
    have hwn : ∀ n : ℕ, wSeq n ≠ 0 := fun n ↦ by
      dsimp [wSeq]; exact smul_ne_zero (inv_ne_zero (by positivity)) he00_ne
    have hmoalm_ne := hmoalm_tendsto.eventually_ne hmwi_ne
    have hDirwri : Filter.Tendsto
        (fun n : ℕ ↦ Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m (wSeq n)))
        Filter.atTop (𝓝 (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P bStar dStar μ m))) :=
      (LDtt.continuous.tendsto _).comp hirwri_tendsto
    have hi : ∀ x : Fin 2, ∀ᶠ n : ℕ in Filter.atTop,
        0 < timeInner (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m (wSeq n)))
          (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m (wSeq n))) x := fun x ↦
      (tendsto_timeInner_apply hDirwri hDirwri x).eventually (lt_mem_nhds (hillum_wmi x))
    filter_upwards [hmoalm_ne, hi 0, hi 1] with n hmn hi0 hi1
    exact ⟨hwn n, hmn, fun x ↦ by fin_cases x; exacts [hi0, hi1]⟩
  obtain ⟨n, hw_ne, hmoalm_ne, hillum_irwri⟩ := hev_n.exists
  have hm_ne_mStar : m ≠ mStar := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num [m, mStar] at h0
  have hunif := figure1_scattering_lagrangian_unification P bStar dStar μ⁻¹ hμ hA (wSeq n)
  exact ⟨m, mStar, bStar, uStar, wSeq n, loc, dStar, μ, hμ, by norm_num [m], by norm_num [mStar],
    hm_ne_mStar, hm_pos, hmStar_pos, hw_ne, hA, hAStar, hsol, hLS, hres_ne, hvAdj_ne, hmwi_ne,
    hmoalm_ne, hillum_adj, hillum_wmi, hillum_irwri, hunif.1.2,
    ⟨hunif.2.1.2.2.1, hunif.2.1.2.2.2.1, hunif.2.1.2.2.2.2⟩,
    ⟨hunif.2.2.2.2.1, hunif.2.2.2.2.2.1, hunif.2.2.2.2.2.2.1, hunif.2.2.2.2.2.2.2⟩⟩

end JointCausalUnificationBenchmark

end Papers.arxiv_2311_11010
