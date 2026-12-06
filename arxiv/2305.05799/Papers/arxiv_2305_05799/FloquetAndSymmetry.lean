module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Dynamics.Flow.EchoState
public import Papers.arxiv_2305_05799.OrbitGeometry
public import Papers.arxiv_2305_05799.RidgeAndRC

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Closed-Loop Floquet Analysis, Symmetry Killing the Square, and `±xcen` Parity Laws

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the Floquet variational and symmetry results from Flynn, Tsachouridis, and Amann,
*Seeing double with a multifunctional reservoir computer* (`arXiv:2305.05799`):

1. **Closed-loop Jacobian & Fréchet derivative**: `closedLoopJacobian`, continuity in `r`,
   matrix factorization `closedLoopJacobian_eq_factor`, `closedLoopJacobian_zero`, and Fréchet
   derivative `hasFDerivAt_closedLoopField`.
2. **Monodromy & unit Floquet multiplier**: `closedLoopMonodromy` and `closedLoopMonodromyAt`,
   variational ODE, Liouville determinant formula, basepoint invariance, and existence of the unit
   Floquet multiplier `1` along any non-stationary periodic closed-loop orbit
   (`exists_unit_floquetMultiplier_of_periodic`, `exists_unit_floquetMultiplier_closedLoopFlow`).
3. **Odd symmetry, contraction, mirror attractors, & `W_out^(2) = 0`**: `openLoopField_neg`,
   `openLoopTrajectory_neg`, exponential contraction
   (`norm_sub_le_exp_of_hasDerivAt_openLoopField`), mirror-attractor conjugacy when
   `readoutSquare Wout = 0`, and ridge-regression vanishing of `readoutSquare`
   (`readoutSquare_rcRidgeSolution_eq_zero_of_perm_anti`) for antiperiodic orbits, coexisting
   antiperiodic pairs, and mirror pairs.
4. **`±xcen` parity laws**: ridge-regression parity `rcRidgeSolution_flip_eq` giving
   `readoutLinear W⁻ = readoutLinear W⁺` and `readoutSquare W⁻ = -readoutSquare W⁺`, open-loop
   `π`-shift transient bounds, steady-state periodic anti-synchronization (both under
   fading-memory / single-time matching for arbitrary `M`, and unconditionally under
   `‖M‖_{op,2} < 1`), and seeing-double parity.

## Source correspondence (`MAIN_rev2_2.tex`)

* Sec. V.A.4 (lines 704–727), Eq. (16): `closedLoopJacobian`,
  `hasFDerivAt_closedLoopField`, `closedLoopMonodromy`, `closedLoopMonodromyAt`,
  `hasDerivAt_closedLoopMonodromy`, `det_closedLoopMonodromy`, `charpoly_closedLoopMonodromyAt`,
  `exists_unit_floquetMultiplier_of_periodic`, `exists_unit_floquetMultiplier_closedLoopFlow`.
* Appendix B.1 (lines 950–982), Eqs. (B1)–(B3): `openLoopField_neg`, `openLoopTrajectory_neg`,
  `closedLoopField_neg_of_readoutSquare_eq_zero`, `closedLoopFlow_neg_of_readoutSquare_eq_zero`,
  `isAttractingSet_neg_image_closedLoopFlow`, `basinOfAttraction_neg_image_closedLoopFlow`,
  `blockFlipMatrix`, `readoutSquare_rcRidgeSolution_eq_zero_of_perm_anti`,
  `readoutSquare_rcReadoutMatrix_eq_zero_of_antiperiodic`,
  `readoutSquare_rcRidgeSolution_append_eq_zero_of_self_antiperiodic`,
  `readoutSquare_rcRidgeSolution_append_eq_zero_of_mirror_pair`.
* Appendix B.3 (lines 1030–1060), Eqs. (B4)–(B9):
  `rcRidgeSolution_flip_eq`, `readoutLinear_flip_eq`, `readoutSquare_flip_eq`,
  `norm_openLoopTrajectory_add_shift_neg_le`, `periodic_openLoop_neg_shift_eq_of_tendsto`,
  `periodic_openLoop_neg_shift_eq_of_at`, `periodic_openLoop_neg_shift_eq_of_opNorm_lt_one`,
  `readoutLinear_seeingDouble_neg_xcen_eq`, `readoutSquare_seeingDouble_neg_xcen_eq`,
  `readoutLinear_seeingDouble_uniform_sample_eq`, `readoutSquare_seeingDouble_uniform_sample_eq`.

## Formalization notes

* Appendix B.1 (lines 970–979), Eq. (B3) in `MAIN_rev2_2.tex` (`arXiv:2305.05799`):
  The text states at equal times `t` that `u_{(C_A^-)}(t) = -u_{(C_A)}(t)` and
  `r_{(C_A^-)}(t) = -r_{(C_A)}(t)`. This negation requires a `π`-shift `t + π`, and open-loop
  trajectories from `r(0) = 0` satisfy `r⁻(t + π) + r⁺(t) → 0` exponentially in the contracting
  steady-state limit (`norm_openLoopTrajectory_add_shift_neg_le`). Note that for general
  non-normal `M`, `M.realSpectralRadius < 1` does not imply `‖M‖_{op,2} < 1` or global periodic
  uniqueness (see `ProjectedBasins.lean`), whereas `‖M‖_{op,2} < 1` (or `M.IsSymm` with
  `M.realSpectralRadius < 1`, in `ProjectedBasins.lean`) is sufficient, and
  `periodic_openLoop_neg_shift_eq_of_tendsto` / `periodic_openLoop_neg_shift_eq_of_at` cover
  arbitrary `M` (including `ρ > 1`) under fading-memory synchronization or single-time matching.
* Appendix B.3 (lines 1030–1060), Eqs. (B4)–(B9):
  The text equates `Y_{x_cen} = -Y_{-x_cen}` and `r_{(C_A)}(t) = -r_{(C_A^-)}(t)` at equal sample
  times `t` and infers the readout-block laws from a pointwise trajectory identity. Pairing holds
  up to a `π` shift (and sample permutation `σ`) after transient decay, and pointwise equality
  along one trajectory need not determine readout matrices without non-degeneracy; finite-sample
  ridge regression (`rcRidgeSolution_flip_eq`) proves both parity laws directly for all `β > 0`.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace

/-! ### 1. Closed-Loop Jacobian and Fréchet Differentiability -/

section ClosedLoopJacobian

private noncomputable def coordProj {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

variable {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
  (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)

/-- Explicit Jacobian matrix $\mathbf{J}(\boldsymbol{r})$ of `closedLoopField γ σ M Win Wout`. -/
noncomputable def closedLoopJacobian (r : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ γ * (-(if i = j then (1 : ℝ) else 0) +
    (1 / Real.cosh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2) *
      (M i j + σ * ∑ d : Fin D,
        Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j)))

/-- Definitional equality for `closedLoopJacobian`. -/
lemma closedLoopJacobian_def (r : EuclideanSpace ℝ (Fin N)) :
    closedLoopJacobian γ σ M Win Wout r = Matrix.of fun i j ↦ γ * (-(if i = j then (1 : ℝ) else 0) +
      (1 / Real.cosh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2) *
        (M i j + σ * ∑ d : Fin D,
          Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j))) := by rfl

/-- Entrywise evaluation of `closedLoopJacobian`. -/
@[simp] lemma closedLoopJacobian_apply (r : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    closedLoopJacobian γ σ M Win Wout r i j = γ * (-(if i = j then (1 : ℝ) else 0) +
      (1 / Real.cosh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2) *
        (M i j + σ * ∑ d : Fin D,
          Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j))) := by rfl

/-- Continuity of `r ↦ closedLoopJacobian γ σ M Win Wout r`. -/
theorem continuous_closedLoopJacobian : Continuous (closedLoopJacobian γ σ M Win Wout) := by
  refine continuous_matrix fun i j ↦ ?_
  have hM : Continuous fun r : EuclideanSpace ℝ (Fin N) ↦ (M.toEuclideanLin r) i :=
    ((coordProj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)).continuous
  have hW : Continuous fun r : EuclideanSpace ℝ (Fin N) ↦
      (Win.toEuclideanLin (psiHat Wout r)) i :=
    ((coordProj i).comp Win.toEuclideanLin.toContinuousLinearMap).continuous.comp
      (contDiff_psiHat Wout).continuous
  have hsech : Continuous fun r : EuclideanSpace ℝ (Fin N) ↦
      1 / Real.cosh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2 :=
    continuous_const.div ((Real.continuous_cosh.comp (hM.add (continuous_const.mul hW))).pow 2)
      fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne'
  have hrj : Continuous fun r : EuclideanSpace ℝ (Fin N) ↦ r j := (coordProj j).continuous
  have hsum : Continuous fun r : EuclideanSpace ℝ (Fin N) ↦
      ∑ d : Fin D, Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j) := by
    induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert d s hd ih =>
        simp only [Finset.sum_insert hd]
        exact (continuous_const.mul
          (continuous_const.add ((continuous_const.mul hrj).mul continuous_const))).add ih
  exact continuous_const.mul
    (continuous_const.add (hsech.mul (continuous_const.add (continuous_const.mul hsum))))

/-- Matrix factorization of `closedLoopJacobian`. -/
theorem closedLoopJacobian_eq_factor (r : EuclideanSpace ℝ (Fin N)) :
    closedLoopJacobian γ σ M Win Wout r =
      γ • (-1 + Matrix.diagonal (fun i ↦ 1 / Real.cosh ((M.toEuclideanLin r) i +
          σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2) *
        (M + σ • (Win * (readoutLinear Wout +
          readoutSquare Wout * Matrix.diagonal (fun j ↦ 2 * r j))))) := by
  ext i j
  simp only [closedLoopJacobian_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.one_apply, Matrix.diagonal_mul, smul_eq_mul]
  congr 3
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 2; exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Trace formula for `closedLoopJacobian`. -/
theorem trace_closedLoopJacobian (r : EuclideanSpace ℝ (Fin N)) :
    (closedLoopJacobian γ σ M Win Wout r).trace =
      γ * (-(N : ℝ) + ∑ i : Fin N, (1 / Real.cosh ((M.toEuclideanLin r) i +
            σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2) *
          (M i i + σ * ∑ d : Fin D,
            Win i d * (readoutLinear Wout d i + 2 * r i * readoutSquare Wout d i))) := by
  simp only [Matrix.trace, Matrix.diag_apply, closedLoopJacobian_apply, ↓reduceIte]
  rw [← Finset.mul_sum]; congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Specialization of `closedLoopJacobian` at `r = 0`. -/
@[simp] theorem closedLoopJacobian_zero :
    closedLoopJacobian γ σ M Win Wout 0 = γ • (-1 + M + σ • (Win * readoutLinear Wout)) := by
  ext i j
  simp only [closedLoopJacobian_apply, map_zero, PiLp.zero_apply, psiHat_zero, mul_zero,
    add_zero, Real.cosh_zero, one_pow, div_one, one_mul, zero_mul, Matrix.smul_apply,
    Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.mul_apply, smul_eq_mul]; ring

/-- When `readoutSquare Wout = 0`, `closedLoopJacobian` is even in `r`. -/
theorem closedLoopJacobian_neg_of_readoutSquare_eq_zero {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
    (h2 : readoutSquare Wout = 0) (r : EuclideanSpace ℝ (Fin N)) :
    closedLoopJacobian γ σ M Win Wout (-r) = closedLoopJacobian γ σ M Win Wout r := by
  ext i j
  simp only [closedLoopJacobian_apply, h2, Matrix.zero_apply, mul_zero, add_zero, map_neg,
    psiHat_neg_of_readoutSquare_eq_zero h2 r, PiLp.neg_apply]
  have harg : -((M.toEuclideanLin r) i) + σ * -((Win.toEuclideanLin (psiHat Wout r)) i) =
      -((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i) := by ring
  rw [harg, Real.cosh_neg]

private theorem hasFDerivAt_psiHat_coord {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) (d : Fin D) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ psiHat Wout x d)
      (∑ j : Fin N, (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j) • coordProj j)
      r := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦ psiHat Wout x d) = fun x ↦ ∑ j : Fin N,
      (readoutLinear Wout d j * x j + readoutSquare Wout d j * x j ^ 2) := by
    ext x
    simp [psiHat_eq_add, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  rw [hfun]; refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ readoutLinear Wout d j * x j)
      (readoutLinear Wout d j • coordProj j) r :=
    ((coordProj j).hasFDerivAt (x := r)).const_mul (readoutLinear Wout d j)
  have hp0 := (hasDerivAt_pow 2 (r j)).comp_hasFDerivAt r ((coordProj j).hasFDerivAt (x := r))
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x j ^ 2)
      ((2 * r j) • coordProj j) r := hp0.congr_fderiv (by ext h; simp)
  have hsq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ readoutSquare Wout d j * x j ^ 2)
      ((2 * r j * readoutSquare Wout d j) • coordProj j) r :=
    (hp.const_mul (readoutSquare Wout d j)).congr_fderiv (by ext h; simp; ring)
  exact (hlin.add hsq).congr_fderiv (by ext h; simp [add_mul])

/-- Exact Fréchet derivative of `closedLoopField γ σ M Win Wout` at `r`. -/
theorem hasFDerivAt_closedLoopField (r : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (closedLoopField γ σ M Win Wout)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopJacobian γ σ M Win Wout r)) r := by
  let z' : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun i ↦
    ((coordProj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)) +
      σ • ∑ d : Fin D, Win i d • ∑ j : Fin N,
        (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j) • coordProj j
  let rowCLM : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := fun i ↦ γ • (-(coordProj i) +
    (1 / Real.cosh ((M.toEuclideanLin r) i +
      σ * (Win.toEuclideanLin (psiHat Wout r)) i) ^ 2) • z' i)
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦
      γ * (-x i + Real.tanh ((M.toEuclideanLin x) i +
        σ * (Win.toEuclideanLin (psiHat Wout x)) i)))
      (ContinuousLinearMap.pi rowCLM) r := by
    rw [hasFDerivAt_pi]; intro i
    have hM := ((coordProj i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)).hasFDerivAt (x := r)
    have hW : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
        (Win.toEuclideanLin (psiHat Wout x)) i)
        (∑ d : Fin D, Win i d • ∑ j : Fin N,
          (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j) • coordProj j) r := by
      have hfun : (fun x : EuclideanSpace ℝ (Fin N) ↦ (Win.toEuclideanLin (psiHat Wout x)) i) =
          fun x ↦ ∑ d : Fin D, Win i d * psiHat Wout x d := by
        ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hfun]
      exact HasFDerivAt.fun_sum fun d _ ↦ (hasFDerivAt_psiHat_coord Wout r d).const_mul (Win i d)
    have htanh := (Real.hasDerivAt_tanh ((M.toEuclideanLin r) i +
      σ * (Win.toEuclideanLin (psiHat Wout r)) i)).comp_hasFDerivAt r (hM.add (hW.const_mul σ))
    exact (((coordProj i).hasFDerivAt (x := r)).neg.add htanh).const_mul γ
  rw [show closedLoopField γ σ M Win Wout =
      ((EuclideanSpace.equiv (Fin N) ℝ).symm : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) ∘
        fun x i ↦ γ * (-x i + Real.tanh ((M.toEuclideanLin x) i +
          σ * (Win.toEuclideanLin (psiHat Wout x)) i)) by funext x; rw [closedLoopField_def]; rfl]
  refine ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp r
    hpi).congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ContinuousLinearMap.pi_apply,
    rowCLM, z', smul_apply, add_apply, neg_apply, sum_apply, smul_eq_mul, coordProj,
    EuclideanSpace.coe_proj, Matrix.toEuclideanCLM_apply_apply, closedLoopJacobian_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hsum_swap :
      (∑ d : Fin D, Win i d *
        ∑ j : Fin N, (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j) * h j) =
      ∑ j : Fin N, (∑ d : Fin D,
        Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j)) * h j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hinner : (∑ x : Fin N, M i x * h x) + σ * ∑ j : Fin N,
      (∑ d : Fin D, Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j)) * h j =
      ∑ j : Fin N, (M i j + σ * ∑ d : Fin D,
        Win i d * (readoutLinear Wout d j + 2 * r j * readoutSquare Wout d j)) * h j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdelta : -h i = ∑ j : Fin N, -(if i = j then (1 : ℝ) else 0) * h j := by
    simp [Finset.sum_ite_eq]
  rw [hsum_swap, hinner, hdelta, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Global Fréchet differentiability of `closedLoopField`. -/
theorem differentiable_closedLoopField : Differentiable ℝ (closedLoopField γ σ M Win Wout) :=
  fun r ↦ (hasFDerivAt_closedLoopField γ σ M Win Wout r).differentiableAt

end ClosedLoopJacobian

/-! ### 2. Monodromy Matrix, Liouville Formula, and Unit Floquet Multiplier -/

section FloquetAnalysis

section MonodromyCore

variable {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
  (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)

/-- Fundamental monodromy matrix $\mathbf{Q}(T)$ integrating $\dot{\mathbf{Q}} =
\mathbf{J}\mathbf{Q}$, $\mathbf{Q}(0) = \mathbf{I}_N$, along `r_orbit`. -/
noncomputable def closedLoopMonodromy (r_orbit : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  TauCeti.dysonSeriesLeft (fun t ↦ closedLoopJacobian γ σ M Win Wout (r_orbit t)) T

/-- Definitional equality for `closedLoopMonodromy`. -/
lemma closedLoopMonodromy_def (r_orbit : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    closedLoopMonodromy γ σ M Win Wout r_orbit T =
      TauCeti.dysonSeriesLeft (fun t ↦ closedLoopJacobian γ σ M Win Wout (r_orbit t)) T := by rfl

/-- At `T = 0`, `closedLoopMonodromy` equals `1`. -/
@[simp] lemma closedLoopMonodromy_zero (r_orbit : ℝ → EuclideanSpace ℝ (Fin N)) :
    closedLoopMonodromy γ σ M Win Wout r_orbit 0 = 1 := TauCeti.dysonSeriesLeft_zero _

/-- Monodromy matrix anchored at basepoint `t₀` over period `T`. -/
noncomputable def closedLoopMonodromyAt (r_orbit : ℝ → EuclideanSpace ℝ (Fin N)) (T t₀ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  TauCeti.monodromyOp (fun t ↦ closedLoopJacobian γ σ M Win Wout (r_orbit t)) T t₀

/-- Definitional equality for `closedLoopMonodromyAt`. -/
lemma closedLoopMonodromyAt_def (r_orbit : ℝ → EuclideanSpace ℝ (Fin N)) (T t₀ : ℝ) :
    closedLoopMonodromyAt γ σ M Win Wout r_orbit T t₀ =
      TauCeti.monodromyOp (fun t ↦ closedLoopJacobian γ σ M Win Wout (r_orbit t)) T t₀ := by rfl

/-- Anchoring `closedLoopMonodromyAt` at `t₀ = 0` recovers `closedLoopMonodromy`. -/
@[simp] lemma closedLoopMonodromyAt_zero_right (r_orbit : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    closedLoopMonodromyAt γ σ M Win Wout r_orbit T 0 =
      closedLoopMonodromy γ σ M Win Wout r_orbit T := TauCeti.monodromyOp_zero_right _ T

/-- Over period `T = 0`, `closedLoopMonodromyAt` for a continuous orbit equals `1`. -/
@[simp] lemma closedLoopMonodromyAt_zero_left {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) (t₀ : ℝ) :
    closedLoopMonodromyAt γ σ M Win Wout r_orbit 0 t₀ = 1 :=
  TauCeti.monodromyOp_zero_left ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr) t₀

/-- Variational matrix ODE $\dot{\mathbf{Q}}(t) = \mathbf{J}(\boldsymbol{r}(t))\mathbf{Q}(t)$. -/
theorem hasDerivAt_closedLoopMonodromy {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) (t : ℝ) :
    HasDerivAt (closedLoopMonodromy γ σ M Win Wout r_orbit)
      (closedLoopJacobian γ σ M Win Wout (r_orbit t) *
        closedLoopMonodromy γ σ M Win Wout r_orbit t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr) t

/-- Invertibility of `closedLoopMonodromy`. -/
theorem isUnit_closedLoopMonodromy {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) (T : ℝ) :
    IsUnit (closedLoopMonodromy γ σ M Win Wout r_orbit T) :=
  TauCeti.isUnit_dysonSeriesLeft ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr) T

/-- Invertibility of `closedLoopMonodromyAt`. -/
theorem isUnit_closedLoopMonodromyAt {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) (T t₀ : ℝ) :
    IsUnit (closedLoopMonodromyAt γ σ M Win Wout r_orbit T t₀) :=
  TauCeti.isUnit_monodromyOp ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr) T t₀

/-- Liouville determinant formula $\det \mathbf{Q}(T) = \exp \int_0^T
\mathrm{tr}\,\mathbf{J}(\boldsymbol{r}(t))\,dt$. -/
theorem det_closedLoopMonodromy {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) (T : ℝ) :
    (closedLoopMonodromy γ σ M Win Wout r_orbit T).det =
      Real.exp (∫ t in 0..T, (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace) :=
  TauCeti.det_dysonSeriesLeft_matrix ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr) T

/-- Liouville determinant formula for `closedLoopMonodromyAt` on a `T`-periodic orbit. -/
theorem det_closedLoopMonodromyAt {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) {T : ℝ} (hper : Function.Periodic r_orbit T) (t₀ : ℝ) :
    (closedLoopMonodromyAt γ σ M Win Wout r_orbit T t₀).det =
      Real.exp (∫ t in 0..T, (closedLoopJacobian γ σ M Win Wout (r_orbit t)).trace) :=
  TauCeti.det_monodromyOp_eq_exp_integral_trace
    ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr)
    (fun t ↦ congrArg (closedLoopJacobian γ σ M Win Wout) (hper t)) t₀

/-- Basepoint invariance of `(closedLoopMonodromyAt ... T t₀).charpoly`. -/
theorem charpoly_closedLoopMonodromyAt {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) {T : ℝ} (hper : Function.Periodic r_orbit T) (t₀ : ℝ) :
    (closedLoopMonodromyAt γ σ M Win Wout r_orbit T t₀).charpoly =
      (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly :=
  TauCeti.charpoly_monodromyOp_eq ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr)
    (fun t ↦ congrArg (closedLoopJacobian γ σ M Win Wout) (hper t)) t₀

/-- Basepoint invariance of `(closedLoopMonodromyAt ... T t₀).trace`. -/
theorem trace_closedLoopMonodromyAt {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : Continuous r_orbit) {T : ℝ} (hper : Function.Periodic r_orbit T) (t₀ : ℝ) :
    (closedLoopMonodromyAt γ σ M Win Wout r_orbit T t₀).trace =
      (closedLoopMonodromy γ σ M Win Wout r_orbit T).trace :=
  TauCeti.trace_monodromyOp_eq ((continuous_closedLoopJacobian γ σ M Win Wout).comp hr)
    (fun t ↦ congrArg (closedLoopJacobian γ σ M Win Wout) (hper t)) t₀

/-- **Unit Floquet multiplier $\mu_1 = 1$ theorem**: along any non-stationary `T`-periodic
solution of the closed-loop RC ODE, the monodromy matrix has eigenvalue `1` with nonzero
eigenvector. -/
theorem exists_unit_floquetMultiplier_of_periodic {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    {T : ℝ} (hper : Function.Periodic r_orbit T)
    (hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t)
    (hne : ∃ t₀ : ℝ, closedLoopField γ σ M Win Wout (r_orbit t₀) ≠ 0) :
    ∃ x₀ : Fin N → ℝ, x₀ ≠ 0 ∧ closedLoopMonodromy γ σ M Win Wout r_orbit T *ᵥ x₀ = x₀ := by
  have hcont : Continuous r_orbit := continuous_iff_continuousAt.mpr fun t ↦ (hsol t).continuousAt
  let A : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ closedLoopJacobian γ σ M Win Wout (r_orbit t)
  have hA : Continuous A := (continuous_closedLoopJacobian γ σ M Win Wout).comp hcont
  have hAper : Function.Periodic A T :=
    fun t ↦ congrArg (closedLoopJacobian γ σ M Win Wout) (hper t)
  let w : ℝ → Fin N → ℝ := fun t ↦ (closedLoopField γ σ M Win Wout (r_orbit t)).ofLp
  have hw_ne : w ≠ 0 := by
    rcases hne with ⟨t₀, ht₀⟩; intro h0; apply ht₀
    exact (EuclideanSpace.equiv (Fin N) ℝ).injective (by simpa [w] using congrFun h0 t₀)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (A t *ᵥ w t) t := fun t ↦ by
    have hf := (hasFDerivAt_closedLoopField γ σ M Win Wout (r_orbit t)).comp_hasDerivAt t (hsol t)
    have hf' := (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hf
    refine hf'.congr_deriv ?_; ext i
    simp [A, w, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simpa only [closedLoopMonodromy_def, one_smul] using
    (TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA hAper 1).mp
      ⟨w, hw_ne, hw_deriv, fun t ↦ by simp [w, hper t]⟩

/-- Variant of `exists_unit_floquetMultiplier_of_periodic` assuming non-stationarity at `t = 0`. -/
theorem exists_unit_floquetMultiplier_of_periodic_zero {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    {T : ℝ} (hper : Function.Periodic r_orbit T)
    (hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t)
    (hne : closedLoopField γ σ M Win Wout (r_orbit 0) ≠ 0) :
    ∃ x₀ : Fin N → ℝ, x₀ ≠ 0 ∧ closedLoopMonodromy γ σ M Win Wout r_orbit T *ᵥ x₀ = x₀ :=
  exists_unit_floquetMultiplier_of_periodic γ σ M Win Wout hper hsol ⟨0, hne⟩

/-- Singularity of `1 - Q(T)` along any non-stationary `T`-periodic closed-loop solution. -/
theorem det_one_sub_closedLoopMonodromy_eq_zero_of_periodic {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    {T : ℝ} (hper : Function.Periodic r_orbit T)
    (hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t)
    (hne : ∃ t₀ : ℝ, closedLoopField γ σ M Win Wout (r_orbit t₀) ≠ 0) :
    (1 - closedLoopMonodromy γ σ M Win Wout r_orbit T).det = 0 := by
  obtain ⟨x₀, hx₀, heig⟩ := exists_unit_floquetMultiplier_of_periodic γ σ M Win Wout hper hsol hne
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨x₀, hx₀, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, heig, sub_self]⟩

/-- `1` is a root of `Q(T).charpoly` along any non-stationary `T`-periodic closed-loop solution. -/
theorem isRoot_charpoly_closedLoopMonodromy_one_of_periodic {r_orbit : ℝ → EuclideanSpace ℝ (Fin N)}
    {T : ℝ} (hper : Function.Periodic r_orbit T)
    (hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t)
    (hne : ∃ t₀ : ℝ, closedLoopField γ σ M Win Wout (r_orbit t₀) ≠ 0) :
    (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly.IsRoot 1 := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have h1 : Matrix.scalar (Fin N) (1 : ℝ) = 1 := by ext i j; simp [Matrix.scalar_apply]
  rw [h1]; exact det_one_sub_closedLoopMonodromy_eq_zero_of_periodic γ σ M Win Wout hper hsol hne

/-- A periodic point `φ T r₀ = r₀` generates a `T`-periodic flow orbit on `ℝ`. -/
theorem periodic_closedLoopFlow_of_apply_eq {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀) :
    Function.Periodic (fun t ↦ closedLoopFlow γ σ M Win Wout t r₀) T := fun t ↦ by
  dsimp only; rw [(closedLoopFlow γ σ M Win Wout).map_add, hper]

/-- **Unit Floquet multiplier along a periodic `closedLoopFlow` orbit**: for any `r₀` with
`closedLoopFlow γ σ M Win Wout T r₀ = r₀` and `closedLoopField γ σ M Win Wout r₀ ≠ 0`, `1` is a
Floquet multiplier of `closedLoopMonodromy`. -/
theorem exists_unit_floquetMultiplier_closedLoopFlow {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀)
    (hne : closedLoopField γ σ M Win Wout r₀ ≠ 0) :
    let r_orbit : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ closedLoopFlow γ σ M Win Wout t r₀
    (∃ x₀ : Fin N → ℝ, x₀ ≠ 0 ∧ closedLoopMonodromy γ σ M Win Wout r_orbit T *ᵥ x₀ = x₀) ∧
      (1 - closedLoopMonodromy γ σ M Win Wout r_orbit T).det = 0 ∧
      (closedLoopMonodromy γ σ M Win Wout r_orbit T).charpoly.IsRoot 1 := by
  intro r_orbit
  have hP := periodic_closedLoopFlow_of_apply_eq γ σ M Win Wout hper
  have hsol : ∀ t : ℝ, HasDerivAt r_orbit (closedLoopField γ σ M Win Wout (r_orbit t)) t :=
    hasDerivAt_closedLoopFlow γ σ M Win Wout r₀
  have hne' : ∃ t₀ : ℝ, closedLoopField γ σ M Win Wout (r_orbit t₀) ≠ 0 :=
    ⟨0, by simpa [r_orbit] using hne⟩
  exact ⟨exists_unit_floquetMultiplier_of_periodic γ σ M Win Wout hP hsol hne',
    det_one_sub_closedLoopMonodromy_eq_zero_of_periodic γ σ M Win Wout hP hsol hne',
    isRoot_charpoly_closedLoopMonodromy_one_of_periodic γ σ M Win Wout hP hsol hne'⟩

end MonodromyCore

section PeriodicFlow

variable {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
  (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
  {r₀ : EuclideanSpace ℝ (Fin N)} (hr₀ : r₀ ∈ unitCube N) {T : ℝ} (hT : T ≠ 0)
  (hper : closedLoopFlow γ σ M Win Wout T r₀ = r₀)
include hγ hr₀ hT hper

/-- Any `r₀ ∈ unitCube N` with nonzero period `T ≠ 0` under `closedLoopFlow` stays in
`unitCube N` for all `t ∈ ℝ`. -/
theorem closedLoopFlow_mem_unitCube_of_periodic (t : ℝ) :
    closedLoopFlow γ σ M Win Wout t r₀ ∈ unitCube N := by
  let φ := closedLoopFlow γ σ M Win Wout
  have hTmem : T ∈ φ.periods r₀ := (φ.mem_periods).mpr hper
  let P : ℝ := |T|; have hPpos : 0 < P := abs_pos.mpr hT
  have hPmem : P ∈ φ.periods r₀ := by
    rcases abs_choice T with h | h
    · simpa [P, h] using hTmem
    · simpa [P, h] using (φ.periods r₀).neg_mem hTmem
  let k : ℤ := ⌊t / P⌋; let s : ℝ := t - (k : ℝ) * P
  have hs0 : 0 ≤ s := by
    have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / P)) hPpos.le
    rw [div_mul_cancel₀ t hPpos.ne'] at hle; exact sub_nonneg.mpr hle
  have hkper : φ ((k : ℝ) * P) r₀ = r₀ := (φ.mem_periods).mp
    (by simpa [zsmul_eq_mul] using (φ.periods r₀).zsmul_mem hPmem k)
  rw [show closedLoopFlow γ σ M Win Wout t r₀ = φ (s + (k : ℝ) * P) r₀ by
    congr 1; dsimp [s]; ring, φ.map_add, hkper]
  exact closedLoopFlow_mem_unitCube hγ σ M Win Wout hr₀ hs0

end PeriodicFlow

end FloquetAnalysis

/-! ### 3. Odd Symmetry, Open-Loop Contraction, Mirror Attractors, and `W_out^(2) = 0` -/

section SymmetryKillsTheSquare

/-- Odd symmetry of `openLoopField` under simultaneous input and state negation. -/
theorem openLoopField_neg {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    openLoopField γ σ M Win (-u) t (-r) = -openLoopField γ σ M Win u t r := by
  ext i; simp only [openLoopField_apply, Pi.neg_apply, map_neg, PiLp.neg_apply]
  have harg : -((M.toEuclideanLin r) i) + σ * -((Win.toEuclideanLin (u t)) i) =
      -((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (u t)) i) := by ring
  rw [harg, Real.tanh_neg]; ring

/-- Negating a continuous driving input negates `openLoopTrajectory` for all `t ∈ ℝ`. -/
theorem openLoopTrajectory_neg {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u)
    (t : ℝ) : openLoopTrajectory γ σ M Win (-u) t = -openLoopTrajectory γ σ M Win u t := by
  symm; refine eq_openLoopTrajectory γ σ M Win hu.neg
    (r := fun s ↦ -openLoopTrajectory γ σ M Win u s) (by simp) (fun s ↦ ?_) t
  exact (hasDerivAt_openLoopTrajectory γ σ M Win hu s).neg.congr_deriv
    (by rw [← openLoopField_neg])

private lemma abs_tanh_sub_tanh_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a)]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 / Real.cosh z ^ 2) hlt
      (fun z _ ↦ Real.continuous_tanh.continuousWithinAt) (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hle : |1 / Real.cosh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), one_div, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (Real.one_le_cosh c)
    have hs : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a), hs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- One-sided exponential contraction / growth bound between any two solutions of the open-loop RC
ODE for `γ > 0`. -/
theorem norm_sub_le_exp_of_hasDerivAt_openLoopField {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin D)) {r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr₁ : ∀ t : ℝ, HasDerivAt r₁ (openLoopField γ σ M Win u t (r₁ t)) t)
    (hr₂ : ∀ t : ℝ, HasDerivAt r₂ (openLoopField γ σ M Win u t (r₂ t)) t)
    {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ‖r₁ t - r₂ t‖ ≤
      Real.exp (γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * (t - t₀)) * ‖r₁ t₀ - r₂ t₀‖ := by
  let κ : ℝ := γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1)
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-(2 * κ * s)) * ‖r₁ s - r₂ s‖ ^ 2
  have h_inner_bound : ∀ s : ℝ, ⟪r₁ s - r₂ s, openLoopField γ σ M Win u s (r₁ s) -
      openLoopField γ σ M Win u s (r₂ s)⟫ ≤ κ * ‖r₁ s - r₂ s‖ ^ 2 := fun s ↦ by
    let tv : EuclideanSpace ℝ (Fin N) :=
      (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦
        Real.tanh ((M.toEuclideanLin (r₁ s)) i + σ * (Win.toEuclideanLin (u s)) i)) -
      (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦
        Real.tanh ((M.toEuclideanLin (r₂ s)) i + σ * (Win.toEuclideanLin (u s)) i))
    have hlin : openLoopField γ σ M Win u s (r₁ s) - openLoopField γ σ M Win u s (r₂ s) =
        γ • (-(r₁ s - r₂ s) + tv) := by ext i; simp [tv]; ring
    have htanh_norm : ‖tv‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖r₁ s - r₂ s‖ := by
      have hsq : ‖tv‖ ^ 2 ≤ ‖M.toEuclideanLin (r₁ s - r₂ s)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [tv, PiLp.sub_apply, PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs,
          sq_abs]
        refine sq_le_sq.mpr ?_
        have harg : ((M.toEuclideanLin (r₁ s)) i + σ * (Win.toEuclideanLin (u s)) i) -
            ((M.toEuclideanLin (r₂ s)) i + σ * (Win.toEuclideanLin (u s)) i) =
            (M.toEuclideanLin (r₁ s - r₂ s)) i := by rw [map_sub]; simp
        simpa [harg] using abs_tanh_sub_tanh_le
          ((M.toEuclideanLin (r₁ s)) i + σ * (Win.toEuclideanLin (u s)) i)
          ((M.toEuclideanLin (r₂ s)) i + σ * (Win.toEuclideanLin (u s)) i)
      refine (le_of_sq_le_sq hsq (norm_nonneg _)).trans ?_
      simpa [Matrix.toEuclideanCLM_apply] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (r₁ s - r₂ s)
    rw [hlin, real_inner_smul_right, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪r₁ s - r₂ s, tv⟫ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖r₁ s - r₂ s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left htanh_norm (norm_nonneg _)).trans_eq (by ring))
    have hsum : -‖r₁ s - r₂ s‖ ^ 2 + ⟪r₁ s - r₂ s, tv⟫ ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * ‖r₁ s - r₂ s‖ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsum hγ.le).trans_eq (by ring)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (Real.exp (-(2 * κ * s)) * (-(2 * κ) * ‖r₁ s - r₂ s‖ ^ 2 +
      2 * ⟪r₁ s - r₂ s, openLoopField γ σ M Win u s (r₁ s) -
        openLoopField γ σ M Win u s (r₂ s)⟫)) s := fun s ↦ by
    have hexp := ((hasDerivAt_id' s).const_mul (2 * κ)).neg.exp
    have hnorm : HasDerivAt (fun τ ↦ ‖r₁ τ - r₂ τ‖ ^ 2) (2 * ⟪r₁ s - r₂ s,
        openLoopField γ σ M Win u s (r₁ s) - openLoopField γ σ M Win u s (r₂ s)⟫) s := by
      have hsub := (hr₁ s).sub (hr₂ s)
      simpa only [real_inner_self_eq_norm_sq, Pi.sub_apply] using
        (hsub.inner ℝ hsub).congr_deriv (by rw [real_inner_comm ((r₁ - r₂) s)]; simp [two_mul])
    exact (hexp.mul hnorm).congr_deriv (by dsimp; ring)
  have hφ_anti : Antitone φ := antitone_of_hasDerivAt_nonpos hφ_deriv fun s ↦
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [h_inner_bound s])
  have hmul : ‖r₁ t - r₂ t‖ ^ 2 ≤ (Real.exp (κ * (t - t₀)) * ‖r₁ t₀ - r₂ t₀‖) ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_left (hφ_anti ht) (Real.exp_pos (2 * κ * t)).le
    have hL : Real.exp (2 * κ * t) * φ t = ‖r₁ t - r₂ t‖ ^ 2 := by
      dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hR : Real.exp (2 * κ * t) * φ t₀ = (Real.exp (κ * (t - t₀)) * ‖r₁ t₀ - r₂ t₀‖) ^ 2 := by
      dsimp [φ]; rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]; congr 1
      rw [show (2 * κ * t + -(2 * κ * t₀)) = ((2 : ℕ) : ℝ) * (κ * (t - t₀)) by push_cast; ring]
    rwa [hL, hR] at hprod
  exact le_of_sq_le_sq hmul (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))

/-- In the contraction regime `‖M‖_{op,2} < 1` with `γ > 0`, any two solutions of the same
open-loop RC ODE converge to zero separation as `t → ∞`. -/
theorem tendsto_norm_sub_zero_of_hasDerivAt_openLoopField {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    {r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr₁ : ∀ t : ℝ, HasDerivAt r₁ (openLoopField γ σ M Win u t (r₁ t)) t)
    (hr₂ : ∀ t : ℝ, HasDerivAt r₂ (openLoopField γ σ M Win u t (r₂ t)) t) :
    Tendsto (fun t : ℝ ↦ ‖r₁ t - r₂ t‖) atTop (𝓝 0) := by
  have hrate : γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) < 0 :=
    mul_neg_of_pos_of_neg hγ (sub_neg.mpr hM)
  have hatBot : Tendsto (fun t : ℝ ↦ γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * (t - 0))
      atTop atBot := by
    simpa only [id_eq, sub_zero] using Filter.Tendsto.const_mul_atTop_of_neg hrate tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦
      Real.exp (γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * (t - 0)) * ‖r₁ 0 - r₂ 0‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp hatBot).mul_const ‖r₁ 0 - r₂ 0‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      norm_sub_le_exp_of_hasDerivAt_openLoopField hγ σ M Win u hr₁ hr₂ ht)

private lemma hasDerivAt_neg_shift_openLoopField {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin D)} (c : ℝ) (hu : ∀ t : ℝ, u₂ (t + c) = -u₁ t)
    {r : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : ∀ t : ℝ, HasDerivAt r (openLoopField γ σ M Win u₂ t (r t)) t) (s : ℝ) :
    HasDerivAt (fun τ ↦ -r (τ + c)) (openLoopField γ σ M Win u₁ s (-r (s + c))) s := by
  have hcomp : HasDerivAt (fun τ ↦ r (τ + c))
      ((1 : ℝ) • openLoopField γ σ M Win u₂ (s + c) (r (s + c))) s :=
    HasDerivAt.scomp s (hr (s + c)) ((hasDerivAt_id' s).add_const c)
  rw [one_smul] at hcomp; refine hcomp.neg.congr_deriv ?_
  rw [← openLoopField_neg]; have harg : (-u₂) (s + c) = u₁ s := by simp [hu s]
  simp only [openLoopField_def, harg]

/-- If `u` is `T_half`-antiperiodic and `r (t₀ + T_half) = -r t₀` at one time `t₀`, then
`r (t + T_half) = -r t` for all `t ∈ ℝ`. -/
theorem antiperiodic_of_hasDerivAt_openLoopField_at {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u) {T_half : ℝ}
    (hu_anti : ∀ t : ℝ, u (t + T_half) = -u t) {r : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : ∀ t : ℝ, HasDerivAt r (openLoopField γ σ M Win u t (r t)) t)
    {t₀ : ℝ} (ht₀ : r (t₀ + T_half) = -r t₀) (t : ℝ) : r (t + T_half) = -r t := by
  let r' : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -r (s + T_half)
  have h1 := ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_openLoopField γ σ M Win hu)
    (lipschitz_openLoopField γ σ M Win u) (t₀ := t₀) (x₀ := r t₀) rfl hr t
  have h2 := ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_openLoopField γ σ M Win hu)
    (lipschitz_openLoopField γ σ M Win u) (t₀ := t₀) (x₀ := r t₀) (γ := r')
    (by simp [r', ht₀]) (hasDerivAt_neg_shift_openLoopField γ σ M Win T_half hu_anti hr) t
  exact neg_eq_iff_eq_neg.mp (by simpa [r'] using h2.trans h1.symm)

/-- Uniqueness of `T`-periodic open-loop RC solutions in the contraction regime `γ > 0`,
`‖M‖_{op,2} < 1` (`T > 0`). -/
theorem periodic_eq_of_hasDerivAt_openLoopField_of_opNorm_lt_one {N D : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (σ : ℝ) {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    {T : ℝ} (hT : 0 < T) {r₁ r₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp₁ : Function.Periodic r₁ T) (hp₂ : Function.Periodic r₂ T)
    (hr₁ : ∀ t : ℝ, HasDerivAt r₁ (openLoopField γ σ M Win u t (r₁ t)) t)
    (hr₂ : ∀ t : ℝ, HasDerivAt r₂ (openLoopField γ σ M Win u t (r₂ t)) t) (t : ℝ) :
    r₁ t = r₂ t := by
  have htend := tendsto_norm_sub_zero_of_hasDerivAt_openLoopField hγ σ hM Win u hr₁ hr₂
  have hseq := htend.comp
    (tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
  have hconst : (fun n : ℕ ↦ ‖r₁ (t + (n : ℝ) * T) - r₂ (t + (n : ℝ) * T)‖) =
      fun _ ↦ ‖r₁ t - r₂ t‖ := by ext n; rw [← nsmul_eq_mul, hp₁.nsmul n t, hp₂.nsmul n t]
  rw [Function.comp_def, hconst] at hseq
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_const_nhds_iff.mp hseq))

/-- In the contraction regime `γ > 0`, `‖M‖_{op,2} < 1`, any `(2 * T_half)`-periodic open-loop
solution (`T_half > 0`) driven by a `T_half`-antiperiodic input is `T_half`-antiperiodic. -/
theorem antiperiodic_of_periodic_openLoopField_of_opNorm_lt_one {N D : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (σ : ℝ) {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D)) {T_half : ℝ}
    (hT : 0 < T_half) (hu_anti : ∀ t : ℝ, u (t + T_half) = -u t)
    {r : ℝ → EuclideanSpace ℝ (Fin N)} (hper : Function.Periodic r (2 * T_half))
    (hr : ∀ t : ℝ, HasDerivAt r (openLoopField γ σ M Win u t (r t)) t) (t : ℝ) :
    r (t + T_half) = -r t := by
  let r' : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -r (s + T_half)
  have hr'_per : Function.Periodic r' (2 * T_half) := fun s ↦ by
    dsimp only [r']; rw [show s + 2 * T_half + T_half = (s + T_half) + 2 * T_half by ring,
      hper (s + T_half)]
  have heq := periodic_eq_of_hasDerivAt_openLoopField_of_opNorm_lt_one hγ σ hM Win u
    (mul_pos two_pos hT) hper hr'_per hr
    (hasDerivAt_neg_shift_openLoopField γ σ M Win T_half hu_anti hr) t
  exact neg_eq_iff_eq_neg.mp (by simpa [r'] using heq.symm)

/-- Transient bound for `openLoopTrajectory` under a `T_half`-antiperiodic driving input. -/
theorem norm_openLoopTrajectory_antiperiodic_le {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u) {T_half : ℝ}
    (hu_anti : ∀ t : ℝ, u (t + T_half) = -u t) {t : ℝ} (ht : 0 ≤ t) :
    ‖openLoopTrajectory γ σ M Win u (t + T_half) + openLoopTrajectory γ σ M Win u t‖ ≤
      Real.exp (γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * t) *
        ‖openLoopTrajectory γ σ M Win u T_half‖ := by
  let r₁ := openLoopTrajectory γ σ M Win u
  let r₂ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -r₁ (s + T_half)
  have hr₁ := hasDerivAt_openLoopTrajectory γ σ M Win hu
  simpa [r₁, r₂, sub_neg_eq_add, add_comm] using
    norm_sub_le_exp_of_hasDerivAt_openLoopField hγ σ M Win u hr₁
      (hasDerivAt_neg_shift_openLoopField γ σ M Win T_half hu_anti hr₁) ht

section MirrorAttractors

variable {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
  (Win : Matrix (Fin N) (Fin D) ℝ) {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
  (h2 : readoutSquare Wout = 0)
include h2

/-- Closed-loop odd symmetry when `readoutSquare Wout = 0`. -/
theorem closedLoopField_neg_of_readoutSquare_eq_zero (r : EuclideanSpace ℝ (Fin N)) :
    closedLoopField γ σ M Win Wout (-r) = -closedLoopField γ σ M Win Wout r := by
  ext i; simp only [closedLoopField_apply, PiLp.neg_apply, map_neg,
    psiHat_neg_of_readoutSquare_eq_zero h2 r]
  have harg : -((M.toEuclideanLin r) i) + σ * -((Win.toEuclideanLin (psiHat Wout r)) i) =
      -((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i) := by ring
  rw [harg, Real.tanh_neg]; ring

/-- Global mirror symmetry of `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem closedLoopFlow_neg_of_readoutSquare_eq_zero (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    closedLoopFlow γ σ M Win Wout t (-r₀) = -closedLoopFlow γ σ M Win Wout t r₀ := by
  symm; let γ_neg : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -closedLoopFlow γ σ M Win Wout s r₀
  have hγ : ∀ s : ℝ, HasDerivAt γ_neg (closedLoopField γ σ M Win Wout (γ_neg s)) s :=
    fun s ↦ (hasDerivAt_closedLoopFlow γ σ M Win Wout r₀ s).neg.congr_deriv
      (closedLoopField_neg_of_readoutSquare_eq_zero γ σ M Win h2 _).symm
  simpa [γ_neg] using eq_closedLoopFlow_of_hasDerivAt γ σ M Win Wout hγ t

/-- When `readoutSquare Wout = 0`, `Homeomorph.neg` is a self-semiconjugacy of `closedLoopFlow`.
-/
theorem isSemiconjugacy_neg_closedLoopFlow :
    Flow.IsSemiconjugacy (Homeomorph.neg (EuclideanSpace ℝ (Fin N)))
      (closedLoopFlow γ σ M Win Wout) (closedLoopFlow γ σ M Win Wout) :=
  ⟨(Homeomorph.neg _).continuous, (Homeomorph.neg _).surjective, fun t r ↦ by
    simpa using (closedLoopFlow_neg_of_readoutSquare_eq_zero γ σ M Win h2 r t).symm⟩

/-- Mirror invariance under `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem isInvariant_neg_image_closedLoopFlow (S : Set (EuclideanSpace ℝ (Fin N))) :
    IsInvariant (closedLoopFlow γ σ M Win Wout) (Neg.neg '' S) ↔
      IsInvariant (closedLoopFlow γ σ M Win Wout) S :=
  (Flow.IsFlowEquivalence.of_isSemiconjugacy
    (isSemiconjugacy_neg_closedLoopFlow γ σ M Win h2)).isInvariant_image_iff S

/-- Mirror minimal sets under `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem isMinimalSet_neg_image_closedLoopFlow (S : Set (EuclideanSpace ℝ (Fin N))) :
    (closedLoopFlow γ σ M Win Wout).IsMinimalSet (Neg.neg '' S) ↔
      (closedLoopFlow γ σ M Win Wout).IsMinimalSet S :=
  (Flow.IsFlowEquivalence.of_isSemiconjugacy
    (isSemiconjugacy_neg_closedLoopFlow γ σ M Win h2)).isMinimalSet_image_iff S

/-- Mirror periodicity under `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem periodic_neg_closedLoopFlow {r₀ : EuclideanSpace ℝ (Fin N)} {T : ℝ} :
    closedLoopFlow γ σ M Win Wout T (-r₀) = -r₀ ↔
      closedLoopFlow γ σ M Win Wout T r₀ = r₀ := by
  rw [closedLoopFlow_neg_of_readoutSquare_eq_zero γ σ M Win h2, neg_inj]

/-- Mirror stationary points under `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem isStationaryPt_neg_closedLoopFlow (r₀ : EuclideanSpace ℝ (Fin N)) :
    (closedLoopFlow γ σ M Win Wout).IsStationaryPt (-r₀) ↔
      (closedLoopFlow γ σ M Win Wout).IsStationaryPt r₀ :=
  ((Flow.IsFlowEquivalence.of_isSemiconjugacy
    (isSemiconjugacy_neg_closedLoopFlow γ σ M Win h2)).isStationaryPt_iff r₀).symm

/-- Mirror basins of attraction under `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem basinOfAttraction_neg_image_closedLoopFlow (S : Set (EuclideanSpace ℝ (Fin N))) :
    Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r)
        (Neg.neg '' S) =
      Neg.neg '' Dynamics.Semigroup.basinOfAttraction
        (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S := by
  ext r
  have hmem : r ∈ Neg.neg '' Dynamics.Semigroup.basinOfAttraction
      (fun t x ↦ closedLoopFlow γ σ M Win Wout t x) S ↔ -r ∈ Dynamics.Semigroup.basinOfAttraction
        (fun t x ↦ closedLoopFlow γ σ M Win Wout t x) S :=
    ⟨fun ⟨x, hx, hxr⟩ ↦ by rwa [← hxr, neg_neg], fun hx ↦ ⟨-r, hx, neg_neg r⟩⟩
  rw [hmem, Dynamics.Semigroup.mem_basinOfAttraction_iff,
    Dynamics.Semigroup.mem_basinOfAttraction_iff]
  have hfun : (fun t : ℝ ↦ Metric.infEDist (closedLoopFlow γ σ M Win Wout t r) (Neg.neg '' S)) =
      fun t : ℝ ↦ Metric.infEDist (closedLoopFlow γ σ M Win Wout t (-r)) S := by
    ext t; rw [← neg_neg (closedLoopFlow γ σ M Win Wout t r),
      ← closedLoopFlow_neg_of_readoutSquare_eq_zero γ σ M Win h2 r t,
      Metric.infEDist_image (isometry_neg (G := EuclideanSpace ℝ (Fin N)))]
  rw [hfun]

/-- Mirror attracting sets under `closedLoopFlow` when `readoutSquare Wout = 0`. -/
theorem isAttractingSet_neg_image_closedLoopFlow (S : Set (EuclideanSpace ℝ (Fin N))) :
    (closedLoopFlow γ σ M Win Wout).IsAttractingSet (Neg.neg '' S) ↔
      (closedLoopFlow γ σ M Win Wout).IsAttractingSet S := by
  have hcl : IsClosed (Neg.neg '' S) ↔ IsClosed S :=
    (Homeomorph.neg (EuclideanSpace ℝ (Fin N))).isClosed_image
  have hint : ∀ B : Set (EuclideanSpace ℝ (Fin N)),
      interior (Neg.neg '' B) = Neg.neg '' interior B := fun B ↦
    ((Homeomorph.neg (EuclideanSpace ℝ (Fin N))).image_interior B).symm
  rw [Flow.isAttractingSet_iff, Flow.isAttractingSet_iff, hcl,
    isInvariant_neg_image_closedLoopFlow γ σ M Win h2,
    basinOfAttraction_neg_image_closedLoopFlow γ σ M Win h2, hint,
    Set.image_subset_image_iff neg_injective, Set.image_nonempty]

end MirrorAttractors

/-- Projected mirror sets under `psiHat Wout` when `readoutSquare Wout = 0`. -/
theorem image_psiHat_neg_image {D N : ℕ} {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
    (h2 : readoutSquare Wout = 0) (S : Set (EuclideanSpace ℝ (Fin N))) :
    psiHat Wout '' (Neg.neg '' S) = Neg.neg '' (psiHat Wout '' S) := by
  ext y; simp only [Set.mem_image, exists_exists_and_eq_and, psiHat_neg_of_readoutSquare_eq_zero h2]

section ForwardMirror

variable {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
  (Win : Matrix (Fin N) (Fin D) ℝ) {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ}
  (h2 : readoutSquare Wout = 0) {r₀ : EuclideanSpace ℝ (Fin N)} (hr₀ : r₀ ∈ unitCube N)
  {t : ℝ} (ht : 0 ≤ t)
include hγ h2 hr₀ ht

/-- Forward mirror symmetry of `closedLoopTrajectory` on `unitCube N`. -/
theorem closedLoopTrajectory_neg_of_readoutSquare_eq_zero :
    closedLoopTrajectory γ σ M Win Wout (-r₀) t = -closedLoopTrajectory γ σ M Win Wout r₀ t := by
  have hr₀_neg : -r₀ ∈ unitCube N := mem_unitCube.mpr fun i ↦ by simpa using mem_unitCube.mp hr₀ i
  rw [← closedLoopFlow_eq_closedLoopTrajectory hγ σ M Win Wout hr₀_neg ht,
    ← closedLoopFlow_eq_closedLoopTrajectory hγ σ M Win Wout hr₀ ht,
    closedLoopFlow_neg_of_readoutSquare_eq_zero γ σ M Win h2 r₀ t]

/-- Forward mirror symmetry of `closedLoopPrediction` on `unitCube N`. -/
theorem closedLoopPrediction_neg_of_readoutSquare_eq_zero :
    closedLoopPrediction γ σ M Win Wout (-r₀) t = -closedLoopPrediction γ σ M Win Wout r₀ t := by
  rw [closedLoopPrediction_def, closedLoopPrediction_def,
    closedLoopTrajectory_neg_of_readoutSquare_eq_zero hγ σ M Win h2 hr₀ ht,
    psiHat_neg_of_readoutSquare_eq_zero h2]

end ForwardMirror

/-- Sign-flip involution matrix `diag(-I_N, I_N)` on `Fin N ⊕ Fin N`. -/
def blockFlipMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1))

/-- Definitional equality for `blockFlipMatrix`. -/
lemma blockFlipMatrix_def (N : ℕ) :
    blockFlipMatrix N = Matrix.diagonal (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) := by rfl

/-- Entrywise evaluation of `blockFlipMatrix`. -/
@[simp] lemma blockFlipMatrix_apply (N : ℕ) (s t : Fin N ⊕ Fin N) :
    blockFlipMatrix N s t =
      if s = t then Sum.elim (fun _ : Fin N ↦ (-1 : ℝ)) (fun _ : Fin N ↦ 1) s else 0 := by
  simp [blockFlipMatrix, Matrix.diagonal_apply]

/-- `blockFlipMatrix N` is an involution. -/
@[simp] theorem blockFlipMatrix_mul_self_eq_one (N : ℕ) :
    blockFlipMatrix N * blockFlipMatrix N = 1 := by
  rw [blockFlipMatrix, Matrix.diagonal_mul_diagonal]
  ext s t; rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- `blockFlipMatrix N` is symmetric. -/
@[simp] theorem blockFlipMatrix_transpose (N : ℕ) :
    (blockFlipMatrix N)ᵀ = blockFlipMatrix N := by simp [blockFlipMatrix]

/-- Action of `(blockFlipMatrix N).toEuclideanLin` on `Sum.inl`. -/
@[simp] theorem blockFlipMatrix_toEuclideanLin_apply_inl {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    ((blockFlipMatrix N).toEuclideanLin x) (Sum.inl i) = -(x (Sum.inl i)) := by
  simp [blockFlipMatrix, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Action of `(blockFlipMatrix N).toEuclideanLin` on `Sum.inr`. -/
@[simp] theorem blockFlipMatrix_toEuclideanLin_apply_inr {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (i : Fin N) :
    ((blockFlipMatrix N).toEuclideanLin x) (Sum.inr i) = x (Sum.inr i) := by
  simp [blockFlipMatrix, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Feature-space parity `qFeature (-r) = (blockFlipMatrix N).toEuclideanLin (qFeature r)`. -/
theorem qFeature_neg_eq_toEuclideanLin {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) :
    qFeature (-r) = (blockFlipMatrix N).toEuclideanLin (qFeature r) := by
  ext s; rcases s with i | i <;> simp [qFeature_apply_inl, qFeature_apply_inr]

/-- Linear readout block of `-(W * blockFlipMatrix N)` equals `readoutLinear W`. -/
theorem readoutLinear_neg_mul_blockFlipMatrix {D N : ℕ}
    (W : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutLinear (-(W * blockFlipMatrix N)) = readoutLinear W := by
  ext d j; simp [blockFlipMatrix_def, Matrix.mul_diagonal]

/-- Quadratic readout block of `-(W * blockFlipMatrix N)` equals `-readoutSquare W`. -/
theorem readoutSquare_neg_mul_blockFlipMatrix {D N : ℕ}
    (W : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutSquare (-(W * blockFlipMatrix N)) = -readoutSquare W := by
  ext d j; simp [blockFlipMatrix_def, Matrix.mul_diagonal]

/-- Conjugation identity for `X Xᵀ` under a sample permutation paired with `blockFlipMatrix N`. -/
theorem sampleMatrix_mul_transpose_flip_eq {K N : ℕ}
    {X₁ X₂ : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (τ : Equiv.Perm (Fin K))
    (hX : ∀ k : Fin K, X₂ (τ k) = (blockFlipMatrix N).toEuclideanLin (X₁ k)) :
    sampleMatrix X₂ * (sampleMatrix X₂)ᵀ =
      blockFlipMatrix N * (sampleMatrix X₁ * (sampleMatrix X₁)ᵀ) * blockFlipMatrix N := by
  ext a b
  have hL : (sampleMatrix X₂ * (sampleMatrix X₂)ᵀ) a b = ∑ k : Fin K, X₂ k a * X₂ k b := by
    simp [Matrix.mul_apply, sampleMatrix_apply]
  have hsum : (∑ k : Fin K, X₂ k a * X₂ k b) =
      ∑ k : Fin K, ((blockFlipMatrix N).toEuclideanLin (X₁ k)) a *
        ((blockFlipMatrix N).toEuclideanLin (X₁ k)) b := by
    rw [← Equiv.sum_comp τ (fun k ↦ X₂ k a * X₂ k b)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hX k]
  let d : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (s : Fin N ⊕ Fin N),
      ((blockFlipMatrix N).toEuclideanLin x) s = d s * x s := fun x s ↦ by
    rcases s with i | i <;> simp [d]
  have hR : (blockFlipMatrix N * (sampleMatrix X₁ * (sampleMatrix X₁)ᵀ) *
      blockFlipMatrix N) a b = d a * (∑ k : Fin K, X₁ k a * X₁ k b) * d b := by
    rw [blockFlipMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [d, Matrix.mul_apply, sampleMatrix_apply, mul_assoc]
  rw [hL, hsum, hR]; simp_rw [hcoord, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Conjugation identity for `(X Xᵀ + β I)⁻¹` (`β > 0`). -/
theorem gram_add_smul_one_inv_flip_eq {K N : ℕ}
    {X₁ X₂ : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (τ : Equiv.Perm (Fin K))
    (hX : ∀ k : Fin K, X₂ (τ k) = (blockFlipMatrix N).toEuclideanLin (X₁ k)) {β : ℝ} (hβ : 0 < β) :
    (sampleMatrix X₂ * (sampleMatrix X₂)ᵀ + β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ =
      blockFlipMatrix N * (sampleMatrix X₁ * (sampleMatrix X₁)ᵀ +
          β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ * blockFlipMatrix N := by
  let J := blockFlipMatrix N
  let G₁ := sampleMatrix X₁ * (sampleMatrix X₁)ᵀ + β • 1
  let G₂ := sampleMatrix X₂ * (sampleMatrix X₂)ᵀ + β • 1
  have hG2 : G₂ = J * G₁ * J := by
    dsimp [G₁, G₂, J]; rw [sampleMatrix_mul_transpose_flip_eq τ hX, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, blockFlipMatrix_mul_self_eq_one]
  have hdet₁ : IsUnit G₁.det :=
    (Matrix.PosDef.det_pos (posDef_sampleMatrix_mul_transpose_add_smul_one X₁ hβ)).ne'.isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc G₂ * (J * G₁⁻¹ * J) = J * G₁ * (J * J) * G₁⁻¹ * J := by
        rw [hG2]; simp only [Matrix.mul_assoc]
    _ = J * (G₁ * G₁⁻¹) * J := by
        rw [blockFlipMatrix_mul_self_eq_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv G₁ hdet₁, Matrix.mul_one, blockFlipMatrix_mul_self_eq_one]

/-- Cross-covariance transformation `Y₂ X₂ᵀ = -(Y₁ X₁ᵀ) J`. -/
theorem sampleMatrix_cross_mul_transpose_flip_eq {K D N : ℕ}
    {X₁ X₂ : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)} {Y₁ Y₂ : Fin K → EuclideanSpace ℝ (Fin D)}
    (τ : Equiv.Perm (Fin K))
    (hX : ∀ k : Fin K, X₂ (τ k) = (blockFlipMatrix N).toEuclideanLin (X₁ k))
    (hY : ∀ k : Fin K, Y₂ (τ k) = -(Y₁ k)) :
    sampleMatrix Y₂ * (sampleMatrix X₂)ᵀ =
      -(sampleMatrix Y₁ * (sampleMatrix X₁)ᵀ) * blockFlipMatrix N := by
  ext i b
  have hL : (sampleMatrix Y₂ * (sampleMatrix X₂)ᵀ) i b = ∑ k : Fin K, Y₂ k i * X₂ k b := by
    simp [Matrix.mul_apply, sampleMatrix_apply]
  have hsum : (∑ k : Fin K, Y₂ k i * X₂ k b) =
      ∑ k : Fin K, (-Y₁ k i) * ((blockFlipMatrix N).toEuclideanLin (X₁ k)) b := by
    rw [← Equiv.sum_comp τ (fun k ↦ Y₂ k i * X₂ k b)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hY k, hX k, PiLp.neg_apply]
  let d : Fin N ⊕ Fin N → ℝ := Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (s : Fin N ⊕ Fin N),
      ((blockFlipMatrix N).toEuclideanLin x) s = d s * x s := fun x s ↦ by
    rcases s with j | j <;> simp [d]
  have hR : (-(sampleMatrix Y₁ * (sampleMatrix X₁)ᵀ) * blockFlipMatrix N) i b =
      -(∑ k : Fin K, Y₁ k i * X₁ k b) * d b := by
    rw [blockFlipMatrix_def, Matrix.mul_diagonal]; simp [d, Matrix.mul_apply, sampleMatrix_apply]
  rw [hL, hsum, hR, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  simp_rw [hcoord]; exact Finset.sum_congr rfl fun k _ ↦ by ring

section FlipCorollaries

variable {K D N : ℕ} {X₁ X₂ : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
  {Y₁ Y₂ : Fin K → EuclideanSpace ℝ (Fin D)} (τ : Equiv.Perm (Fin K))
  (hX : ∀ k : Fin K, X₂ (τ k) = (blockFlipMatrix N).toEuclideanLin (X₁ k))
  (hY : ∀ k : Fin K, Y₂ (τ k) = -(Y₁ k)) {β : ℝ} (hβ : 0 < β)
include τ hX hY hβ

/-- Exact ridge-regression conjugation law (`β > 0`). -/
theorem rcRidgeSolution_flip_eq :
    rcRidgeSolution X₂ Y₂ β = -(rcRidgeSolution X₁ Y₁ β * blockFlipMatrix N) := by
  rw [rcRidgeSolution_def, rcRidgeSolution_def,
    sampleMatrix_cross_mul_transpose_flip_eq τ hX hY,
    gram_add_smul_one_inv_flip_eq τ hX hβ]
  let J := blockFlipMatrix N; let C := sampleMatrix Y₁ * (sampleMatrix X₁)ᵀ
  let Ginv := (sampleMatrix X₁ * (sampleMatrix X₁)ᵀ +
    β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹
  change (-C * J) * (J * Ginv * J) = -((C * Ginv) * J)
  calc (-C * J) * (J * Ginv * J) = -C * (J * J) * Ginv * J := by simp only [Matrix.mul_assoc]
    _ = -((C * Ginv) * J) := by
          rw [blockFlipMatrix_mul_self_eq_one, Matrix.mul_one, Matrix.neg_mul, Matrix.neg_mul]

/-- Linear readout parity under `rcRidgeSolution_flip_eq`. -/
theorem readoutLinear_flip_eq :
    readoutLinear (rcRidgeSolution X₂ Y₂ β) = readoutLinear (rcRidgeSolution X₁ Y₁ β) := by
  rw [rcRidgeSolution_flip_eq τ hX hY hβ, readoutLinear_neg_mul_blockFlipMatrix]

/-- Quadratic readout parity under `rcRidgeSolution_flip_eq`. -/
theorem readoutSquare_flip_eq :
    readoutSquare (rcRidgeSolution X₂ Y₂ β) = -readoutSquare (rcRidgeSolution X₁ Y₁ β) := by
  rw [rcRidgeSolution_flip_eq τ hX hY hβ, readoutSquare_neg_mul_blockFlipMatrix]

end FlipCorollaries

section PermAnti

variable {K N : ℕ} {X : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (τ : Equiv.Perm (Fin K))
  (hX : ∀ k : Fin K, X (τ k) = (blockFlipMatrix N).toEuclideanLin (X k))
include hX

/-- Self-antiperiodic symmetry commutes `X Xᵀ + β I` with `blockFlipMatrix N`. -/
theorem commute_gram_blockFlipMatrix_of_perm_anti (β : ℝ) :
    (sampleMatrix X * (sampleMatrix X)ᵀ +
        β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) * blockFlipMatrix N =
      blockFlipMatrix N * (sampleMatrix X * (sampleMatrix X)ᵀ +
          β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) := by
  have h1 := sampleMatrix_mul_transpose_flip_eq τ hX
  have h2 : (sampleMatrix X * (sampleMatrix X)ᵀ) * blockFlipMatrix N =
      blockFlipMatrix N * (sampleMatrix X * (sampleMatrix X)ᵀ) := by
    calc (sampleMatrix X * (sampleMatrix X)ᵀ) * blockFlipMatrix N
        = (blockFlipMatrix N * (sampleMatrix X * (sampleMatrix X)ᵀ) * blockFlipMatrix N) *
            blockFlipMatrix N := by nth_rw 1 [h1]
      _ = _ := by simp only [Matrix.mul_assoc, blockFlipMatrix_mul_self_eq_one, Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.mul_add, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

/-- Self-antiperiodic symmetry commutes `(X Xᵀ + β I)⁻¹` with `blockFlipMatrix N`. -/
theorem commute_gram_inv_blockFlipMatrix_of_perm_anti {β : ℝ} (hβ : 0 < β) :
    (sampleMatrix X * (sampleMatrix X)ᵀ +
        β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ * blockFlipMatrix N =
      blockFlipMatrix N * (sampleMatrix X * (sampleMatrix X)ᵀ +
          β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ := by
  have hinv := gram_add_smul_one_inv_flip_eq τ hX hβ
  calc _ = (blockFlipMatrix N * (sampleMatrix X * (sampleMatrix X)ᵀ +
          β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ * blockFlipMatrix N) *
          blockFlipMatrix N := by nth_rw 1 [hinv]
    _ = _ := by simp only [Matrix.mul_assoc, blockFlipMatrix_mul_self_eq_one, Matrix.mul_one]

/-- Off-diagonal `(inl i, inr j)` entries of `X Xᵀ + β I` vanish under self-antiperiodic
symmetry. -/
theorem gram_apply_inl_inr_eq_zero_of_perm_anti (β : ℝ) (i j : Fin N) :
    (sampleMatrix X * (sampleMatrix X)ᵀ +
      β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) (Sum.inl i) (Sum.inr j) = 0 := by
  have h := congrFun (congrFun (commute_gram_blockFlipMatrix_of_perm_anti τ hX β)
    (Sum.inl i)) (Sum.inr j)
  rw [blockFlipMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  simp only [Sum.elim_inr, Sum.elim_inl, mul_one, neg_one_mul] at h; linarith

/-- Off-diagonal `(inl i, inr j)` entries of `(X Xᵀ + β I)⁻¹` vanish under self-antiperiodic
symmetry. -/
theorem gram_inv_apply_inl_inr_eq_zero_of_perm_anti {β : ℝ} (hβ : 0 < β) (i j : Fin N) :
    (sampleMatrix X * (sampleMatrix X)ᵀ +
      β • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))⁻¹ (Sum.inl i) (Sum.inr j) = 0 := by
  have h := congrFun (congrFun (commute_gram_inv_blockFlipMatrix_of_perm_anti τ hX hβ)
    (Sum.inl i)) (Sum.inr j)
  rw [blockFlipMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  simp only [Sum.elim_inr, Sum.elim_inl, mul_one, neg_one_mul] at h; linarith

end PermAnti

/-- Right-block columns `(i, Sum.inr j)` of `Y Xᵀ` vanish under self-antiperiodic symmetry. -/
theorem cross_apply_inr_eq_zero_of_perm_anti {K D N : ℕ}
    {X : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)} {Y : Fin K → EuclideanSpace ℝ (Fin D)}
    (τ : Equiv.Perm (Fin K)) (hX : ∀ k : Fin K, X (τ k) = (blockFlipMatrix N).toEuclideanLin (X k))
    (hY : ∀ k : Fin K, Y (τ k) = -(Y k)) (i : Fin D) (j : Fin N) :
    (sampleMatrix Y * (sampleMatrix X)ᵀ) i (Sum.inr j) = 0 := by
  have h := congrFun (congrFun (sampleMatrix_cross_mul_transpose_flip_eq τ hX hY) i) (Sum.inr j)
  rw [blockFlipMatrix_def, Matrix.mul_diagonal] at h
  simp only [Matrix.neg_apply, Sum.elim_inr, mul_one] at h; linarith

/-- **Symmetry kills the square (general permutation theorem)**: if `(X, Y)` admits a sample
permutation `τ` flipping `X` via `blockFlipMatrix N` and negating `Y`, then
`readoutSquare (rcRidgeSolution X Y β) = 0` for all `β > 0`. -/
theorem readoutSquare_rcRidgeSolution_eq_zero_of_perm_anti {K D N : ℕ}
    {X : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)} {Y : Fin K → EuclideanSpace ℝ (Fin D)}
    (τ : Equiv.Perm (Fin K)) (hX : ∀ k : Fin K, X (τ k) = (blockFlipMatrix N).toEuclideanLin (X k))
    (hY : ∀ k : Fin K, Y (τ k) = -(Y k)) {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcRidgeSolution X Y β) = 0 := by
  have heq := readoutSquare_flip_eq τ hX hY hβ
  ext d j; have h := congrFun (congrFun heq d) j
  simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢; linarith

/-- Half-period cyclic shift permutation on `Fin (2 * m)`. -/
def halfShiftPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun k := if h : k.1 < m then ⟨k.1 + m, by omega⟩ else ⟨k.1 - m, by omega⟩
  invFun k := if h : k.1 < m then ⟨k.1 + m, by omega⟩ else ⟨k.1 - m, by omega⟩
  left_inv k := by
    have hk := k.isLt; ext; by_cases h1 : k.1 < m
    · simp [h1, (by dsimp; omega : ¬ (⟨k.1 + m, by omega⟩ : Fin (2 * m)).1 < m)]
    · simp [h1, (by dsimp; omega : (⟨k.1 - m, by omega⟩ : Fin (2 * m)).1 < m)]; omega
  right_inv k := by
    have hk := k.isLt; ext; by_cases h1 : k.1 < m
    · simp [h1, (by dsimp; omega : ¬ (⟨k.1 + m, by omega⟩ : Fin (2 * m)).1 < m)]
    · simp [h1, (by dsimp; omega : (⟨k.1 - m, by omega⟩ : Fin (2 * m)).1 < m)]; omega

/-- Value of `halfShiftPerm m k` when `k.1 < m`. -/
lemma halfShiftPerm_apply_lt {m : ℕ} {k : Fin (2 * m)} (hk : k.1 < m) :
    (halfShiftPerm m k).1 = k.1 + m := by simp [halfShiftPerm, hk]

/-- Value of `halfShiftPerm m k` when `m ≤ k.1`. -/
lemma halfShiftPerm_apply_ge {m : ℕ} {k : Fin (2 * m)} (hk : m ≤ k.1) :
    (halfShiftPerm m k).1 = k.1 - m := by
  have hnot : ¬ k.1 < m := not_lt.mpr hk; simp [halfShiftPerm, hnot]

/-- For `0 < m`, `halfShiftPerm m k` coincides with modular addition `k + ⟨m, _⟩`. -/
lemma halfShiftPerm_eq_add {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    halfShiftPerm m k = k + ⟨m, by omega⟩ := by
  have hklt := k.isLt; ext; rw [Fin.val_add]; dsimp only
  by_cases hk : k.1 < m
  · rw [halfShiftPerm_apply_lt hk, Nat.mod_eq_of_lt (by omega)]
  · have hge : m ≤ k.1 := le_of_not_gt hk
    rw [halfShiftPerm_apply_ge hge, show k.1 + m = 2 * m + (k.1 - m) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Single antiperiodic orbit: half-period negation kills `readoutSquare` for `β > 0`. -/
theorem readoutSquare_rcReadoutMatrix_eq_zero_of_antiperiodic {m D N : ℕ}
    (r : Fin (2 * m) → EuclideanSpace ℝ (Fin N)) (u : Fin (2 * m) → EuclideanSpace ℝ (Fin D))
    (hr : ∀ k : Fin (2 * m), r (halfShiftPerm m k) = -r k)
    (hu : ∀ k : Fin (2 * m), u (halfShiftPerm m k) = -u k) {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcReadoutMatrix r u β) = 0 := by
  rw [rcReadoutMatrix_def]
  exact readoutSquare_rcRidgeSolution_eq_zero_of_perm_anti (halfShiftPerm m)
    (fun k ↦ by simp [hr k, qFeature_neg_eq_toEuclideanLin]) hu hβ

/-- Variant of `readoutSquare_rcReadoutMatrix_eq_zero_of_antiperiodic` using `k + ⟨m, _⟩`. -/
theorem readoutSquare_rcReadoutMatrix_eq_zero_of_half_add {m D N : ℕ} (hm : 0 < m)
    (r : Fin (2 * m) → EuclideanSpace ℝ (Fin N)) (u : Fin (2 * m) → EuclideanSpace ℝ (Fin D))
    (hr : ∀ k : Fin (2 * m), r (k + ⟨m, by omega⟩) = -r k)
    (hu : ∀ k : Fin (2 * m), u (k + ⟨m, by omega⟩) = -u k) {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcReadoutMatrix r u β) = 0 :=
  readoutSquare_rcReadoutMatrix_eq_zero_of_antiperiodic r u
    (fun k ↦ by rw [halfShiftPerm_eq_add hm]; exact hr k)
    (fun k ↦ by rw [halfShiftPerm_eq_add hm]; exact hu k) hβ

private def appendPerm {K₁ K₂ : ℕ} (τ₁ : Equiv.Perm (Fin K₁)) (τ₂ : Equiv.Perm (Fin K₂)) :
    Equiv.Perm (Fin (K₁ + K₂)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)

private lemma appendPerm_apply_castAdd {K₁ K₂ : ℕ} (τ₁ : Equiv.Perm (Fin K₁))
    (τ₂ : Equiv.Perm (Fin K₂)) (k : Fin K₁) :
    appendPerm τ₁ τ₂ (Fin.castAdd K₂ k) = Fin.castAdd K₂ (τ₁ k) := by
  dsimp [appendPerm]; rw [finSumFinEquiv_symm_apply_castAdd]; simp [finSumFinEquiv_apply_left]

private lemma appendPerm_apply_natAdd {K₁ K₂ : ℕ} (τ₁ : Equiv.Perm (Fin K₁))
    (τ₂ : Equiv.Perm (Fin K₂)) (k : Fin K₂) :
    appendPerm τ₁ τ₂ (Fin.natAdd K₁ k) = Fin.natAdd K₁ (τ₂ k) := by
  dsimp [appendPerm]; rw [finSumFinEquiv_symm_apply_natAdd]; simp [finSumFinEquiv_apply_right]

/-- Coexisting self-antiperiodic pair: `readoutSquare` vanishes for all `β > 0`. -/
theorem readoutSquare_rcRidgeSolution_append_eq_zero_of_self_antiperiodic {K₁ K₂ D N : ℕ}
    (rA : Fin K₁ → EuclideanSpace ℝ (Fin N)) (uA : Fin K₁ → EuclideanSpace ℝ (Fin D))
    (rB : Fin K₂ → EuclideanSpace ℝ (Fin N)) (uB : Fin K₂ → EuclideanSpace ℝ (Fin D))
    (τA : Equiv.Perm (Fin K₁)) (τB : Equiv.Perm (Fin K₂))
    (hrA : ∀ k : Fin K₁, rA (τA k) = -rA k) (huA : ∀ k : Fin K₁, uA (τA k) = -uA k)
    (hrB : ∀ k : Fin K₂, rB (τB k) = -rB k) (huB : ∀ k : Fin K₂, uB (τB k) = -uB k)
    {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcRidgeSolution (Fin.append (qFeature ∘ rA) (qFeature ∘ rB))
      (Fin.append uA uB) β) = 0 := by
  refine readoutSquare_rcRidgeSolution_eq_zero_of_perm_anti (appendPerm τA τB) ?_ ?_ hβ
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [appendPerm_apply_castAdd, Fin.append_left, hrA i, qFeature_neg_eq_toEuclideanLin]
    · simp [appendPerm_apply_natAdd, Fin.append_right, hrB i, qFeature_neg_eq_toEuclideanLin]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [appendPerm_apply_castAdd, Fin.append_left, huA i]
    · simp [appendPerm_apply_natAdd, Fin.append_right, huB i]

/-- Specialization to two half-period antiperiodic trajectories of sample lengths `2 * m₁`,
`2 * m₂`. -/
theorem readoutSquare_rcRidgeSolution_append_eq_zero_of_half_add_pair {m₁ m₂ D N : ℕ}
    (rA : Fin (2 * m₁) → EuclideanSpace ℝ (Fin N)) (uA : Fin (2 * m₁) → EuclideanSpace ℝ (Fin D))
    (rB : Fin (2 * m₂) → EuclideanSpace ℝ (Fin N)) (uB : Fin (2 * m₂) → EuclideanSpace ℝ (Fin D))
    (hrA : ∀ k : Fin (2 * m₁), rA (halfShiftPerm m₁ k) = -rA k)
    (huA : ∀ k : Fin (2 * m₁), uA (halfShiftPerm m₁ k) = -uA k)
    (hrB : ∀ k : Fin (2 * m₂), rB (halfShiftPerm m₂ k) = -rB k)
    (huB : ∀ k : Fin (2 * m₂), uB (halfShiftPerm m₂ k) = -uB k) {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcRidgeSolution (Fin.append (qFeature ∘ rA) (qFeature ∘ rB))
      (Fin.append uA uB) β) = 0 :=
  readoutSquare_rcRidgeSolution_append_eq_zero_of_self_antiperiodic rA uA rB uB
    (halfShiftPerm m₁) (halfShiftPerm m₂) hrA huA hrB huB hβ

private def mirrorSwapPerm {K : ℕ} (σ : Equiv.Perm (Fin K)) : Equiv.Perm (Fin (K + K)) :=
  finSumFinEquiv.symm.trans
    (((Equiv.sumComm (Fin K) (Fin K)).trans (Equiv.sumCongr σ⁻¹ σ)).trans finSumFinEquiv)

private lemma mirrorSwapPerm_apply_castAdd {K : ℕ} (σ : Equiv.Perm (Fin K)) (k : Fin K) :
    mirrorSwapPerm σ (Fin.castAdd K k) = Fin.natAdd K (σ k) := by
  dsimp [mirrorSwapPerm]; rw [finSumFinEquiv_symm_apply_castAdd]; simp [finSumFinEquiv_apply_right]

private lemma mirrorSwapPerm_apply_natAdd {K : ℕ} (σ : Equiv.Perm (Fin K)) (k : Fin K) :
    mirrorSwapPerm σ (Fin.natAdd K k) = Fin.castAdd K (σ⁻¹ k) := by
  dsimp [mirrorSwapPerm]; rw [finSumFinEquiv_symm_apply_natAdd]; simp [finSumFinEquiv_apply_left]

/-- Mirror pair with index permutation `σ`: if `rB (σ k) = -rA k` and `uB (σ k) = -uA k`, then
`readoutSquare` vanishes for all `β > 0`. -/
theorem readoutSquare_rcRidgeSolution_append_eq_zero_of_mirror_pair {K D N : ℕ}
    (rA rB : Fin K → EuclideanSpace ℝ (Fin N)) (uA uB : Fin K → EuclideanSpace ℝ (Fin D))
    (σ : Equiv.Perm (Fin K)) (hr : ∀ k : Fin K, rB (σ k) = -rA k)
    (hu : ∀ k : Fin K, uB (σ k) = -uA k) {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcRidgeSolution (Fin.append (qFeature ∘ rA) (qFeature ∘ rB))
      (Fin.append uA uB) β) = 0 := by
  refine readoutSquare_rcRidgeSolution_eq_zero_of_perm_anti (mirrorSwapPerm σ) ?_ ?_ hβ
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [mirrorSwapPerm_apply_castAdd, Fin.append_left, Fin.append_right, Function.comp_apply,
        Function.comp_apply, hr i, qFeature_neg_eq_toEuclideanLin]
    · have hr' : rA (σ⁻¹ i) = -rB i := by
        have h := hr (σ⁻¹ i); change rB (σ (σ.symm i)) = _ at h
        rw [σ.apply_symm_apply] at h; rw [h, neg_neg]
      rw [mirrorSwapPerm_apply_natAdd, Fin.append_left, Fin.append_right, Function.comp_apply,
        Function.comp_apply, hr', qFeature_neg_eq_toEuclideanLin]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [mirrorSwapPerm_apply_castAdd, Fin.append_left, Fin.append_right, hu i]
    · have hu' : uA (σ⁻¹ i) = -uB i := by
        have h := hu (σ⁻¹ i); change uB (σ (σ.symm i)) = _ at h
        rw [σ.apply_symm_apply] at h; rw [h, neg_neg]
      rw [mirrorSwapPerm_apply_natAdd, Fin.append_left, Fin.append_right, hu']

/-- Unshifted mirror pair (`rB k = -rA k`, `uB k = -uA k`): `readoutSquare = 0` for all `β > 0`.
-/
theorem readoutSquare_rcRidgeSolution_append_eq_zero_of_mirror {K D N : ℕ}
    (rA rB : Fin K → EuclideanSpace ℝ (Fin N)) (uA uB : Fin K → EuclideanSpace ℝ (Fin D))
    (hr : ∀ k : Fin K, rB k = -rA k) (hu : ∀ k : Fin K, uB k = -uA k) {β : ℝ} (hβ : 0 < β) :
    readoutSquare (rcRidgeSolution (Fin.append (qFeature ∘ rA) (qFeature ∘ rB))
      (Fin.append uA uB) β) = 0 :=
  readoutSquare_rcRidgeSolution_append_eq_zero_of_mirror_pair rA rB uA uB 1 hr hu hβ

end SymmetryKillsTheSquare

/-! ### 4. `±xcen` Parity Laws for Open-Loop Responses and Trained Readouts -/

section PlusMinusXcenParity

/-- If `u⁻ (t + c) = -u⁺ t` and `r⁺` solves the `u⁺`-driven open-loop ODE, then `-r⁺` solves the
`c`-shifted `u⁻`-driven open-loop ODE. -/
theorem hasDerivAt_neg_of_shifted_openLoopField {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin D)} (c : ℝ)
    (hu_shift : ∀ t : ℝ, u_neg (t + c) = -u_pos t) {r_pos : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : ∀ t : ℝ, HasDerivAt r_pos (openLoopField γ σ M Win u_pos t (r_pos t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ -r_pos s) (openLoopField γ σ M Win u_neg (t + c) (-r_pos t)) t := by
  refine (hr t).neg.congr_deriv ?_
  rw [← openLoopField_neg]; have harg : (-u_pos) t = u_neg (t + c) := by simp [hu_shift t]
  simp only [openLoopField_def, harg]

/-- Specialized `π`-shift symmetry for `seeingDoubleInput bx by_ (±xcen) (±ycen)`. -/
theorem hasDerivAt_neg_shifted_seeingDouble {N : ℕ} (γ σ bx by_ xcen ycen : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin 2) ℝ)
    {r_pos : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : ∀ t : ℝ, HasDerivAt r_pos
      (openLoopField γ σ M Win (seeingDoubleInput bx by_ xcen ycen) t (r_pos t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ -r_pos s)
      (openLoopField γ σ M Win (seeingDoubleInput bx by_ (-xcen) (-ycen)) (t + Real.pi)
        (-r_pos t)) t :=
  hasDerivAt_neg_of_shifted_openLoopField γ σ M Win Real.pi
    (seeingDoubleInput_neg_center_add_pi bx by_ xcen ycen) hr t

/-- Transient decay bound under `u⁻ (t + c) = -u⁺ t` for `t ≥ 0`. -/
theorem norm_openLoopTrajectory_add_shift_neg_le {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin D)} (hp : Continuous u_pos) (hm : Continuous u_neg)
    (c : ℝ) (hu_shift : ∀ t : ℝ, u_neg (t + c) = -u_pos t) {t : ℝ} (ht : 0 ≤ t) :
    ‖openLoopTrajectory γ σ M Win u_neg (t + c) + openLoopTrajectory γ σ M Win u_pos t‖ ≤
      Real.exp (γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * t) *
        ‖openLoopTrajectory γ σ M Win u_neg c‖ := by
  let r₁ := openLoopTrajectory γ σ M Win u_pos
  let r_neg := openLoopTrajectory γ σ M Win u_neg
  let r₂ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -r_neg (s + c)
  have hr₁ := hasDerivAt_openLoopTrajectory γ σ M Win hp
  have hr₂ := hasDerivAt_neg_shift_openLoopField γ σ M Win c hu_shift
    (hasDerivAt_openLoopTrajectory γ σ M Win hm)
  simpa [r₁, r₂, r_neg, sub_neg_eq_add, add_comm] using
    norm_sub_le_exp_of_hasDerivAt_openLoopField hγ σ M Win u_pos hr₁ hr₂ ht

/-- Specialized `π`-shift transient bound for `seeingDoubleInput bx by_ (±xcen) (±ycen)`. -/
theorem norm_openLoopTrajectory_seeingDouble_add_pi_neg_le {N : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (σ bx by_ xcen ycen : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin 2) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖openLoopTrajectory γ σ M Win (seeingDoubleInput bx by_ (-xcen) (-ycen)) (t + Real.pi) +
        openLoopTrajectory γ σ M Win (seeingDoubleInput bx by_ xcen ycen) t‖ ≤
      Real.exp (γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * t) *
        ‖openLoopTrajectory γ σ M Win (seeingDoubleInput bx by_ (-xcen) (-ycen)) Real.pi‖ :=
  norm_openLoopTrajectory_add_shift_neg_le hγ σ M Win
    (continuous_seeingDoubleInput bx by_ xcen ycen)
    (continuous_seeingDoubleInput bx by_ (-xcen) (-ycen)) Real.pi
    (seeingDoubleInput_neg_center_add_pi bx by_ xcen ycen) ht

/-- Asymptotic convergence `r⁻(t + c) + r⁺(t) → 0` when `γ > 0` and `‖M‖_{op,2} < 1`. -/
theorem tendsto_norm_openLoopTrajectory_add_shift_neg_zero {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin D)}
    (hp : Continuous u_pos) (hm : Continuous u_neg) (c : ℝ)
    (hu_shift : ∀ t : ℝ, u_neg (t + c) = -u_pos t) :
    Tendsto (fun t : ℝ ↦
      ‖openLoopTrajectory γ σ M Win u_neg (t + c) + openLoopTrajectory γ σ M Win u_pos t‖)
      atTop (𝓝 0) := by
  have hrate : γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) < 0 :=
    mul_neg_of_pos_of_neg hγ (sub_neg.mpr hM)
  have hatBot : Tendsto (fun t : ℝ ↦ γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * t)
      atTop atBot := by
    simpa only [id_eq] using Filter.Tendsto.const_mul_atTop_of_neg hrate tendsto_id
  have hlim : Tendsto (fun t : ℝ ↦
      Real.exp (γ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ - 1) * t) *
        ‖openLoopTrajectory γ σ M Win u_neg c‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp hatBot).mul_const ‖openLoopTrajectory γ σ M Win u_neg c‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      norm_openLoopTrajectory_add_shift_neg_le hγ σ M Win hp hm c hu_shift ht)

/-- Steady-state periodic anti-synchronization `r⁻ (t + c) = -r⁺ t` for arbitrary `M`
(including `ρ(M) > 1`) under fading-memory synchronization `‖r⁻(t + c) + r⁺(t)‖ → 0`. -/
theorem periodic_openLoop_neg_shift_eq_of_tendsto {N : ℕ} {c T : ℝ} (hT : 0 < T)
    {r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp_pos : Function.Periodic r_pos T) (hp_neg : Function.Periodic r_neg T)
    (htend : Tendsto (fun t : ℝ ↦ ‖r_neg (t + c) + r_pos t‖) atTop (𝓝 0)) (t : ℝ) :
    r_neg (t + c) = -r_pos t := by
  have hseq := htend.comp
    (tendsto_atTop_add_const_left atTop t (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
  have hconst : (fun n : ℕ ↦ ‖r_neg (t + (n : ℝ) * T + c) + r_pos (t + (n : ℝ) * T)‖) =
      fun _ ↦ ‖r_neg (t + c) + r_pos t‖ := by
    ext n; rw [show t + (n : ℝ) * T + c = (t + c) + (n : ℝ) * T by ring, ← nsmul_eq_mul,
      hp_neg.nsmul n (t + c), hp_pos.nsmul n t]
  rw [Function.comp_def, hconst] at hseq
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (tendsto_const_nhds_iff.mp hseq))

/-- Steady-state periodic anti-synchronization `r⁻ (t + c) = -r⁺ t` for arbitrary `M` when
`r⁻ (t₀ + c) = -r⁺ t₀` holds at a single time `t₀`. -/
theorem periodic_openLoop_neg_shift_eq_of_at {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin D)} (hp : Continuous u_pos)
    (c : ℝ) (hu_shift : ∀ t : ℝ, u_neg (t + c) = -u_pos t)
    {r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr_pos : ∀ t : ℝ, HasDerivAt r_pos (openLoopField γ σ M Win u_pos t (r_pos t)) t)
    (hr_neg : ∀ t : ℝ, HasDerivAt r_neg (openLoopField γ σ M Win u_neg t (r_neg t)) t)
    {t₀ : ℝ} (ht₀ : r_neg (t₀ + c) = -r_pos t₀) (t : ℝ) :
    r_neg (t + c) = -r_pos t := by
  let r' : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -r_neg (s + c)
  have h1 := ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_openLoopField γ σ M Win hp)
    (lipschitz_openLoopField γ σ M Win u_pos) (t₀ := t₀) (x₀ := r_pos t₀) rfl hr_pos t
  have h2 := ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_openLoopField γ σ M Win hp)
    (lipschitz_openLoopField γ σ M Win u_pos) (t₀ := t₀) (x₀ := r_pos t₀) (γ := r')
    (by simp [r', ht₀]) (hasDerivAt_neg_shift_openLoopField γ σ M Win c hu_shift hr_neg) t
  exact neg_eq_iff_eq_neg.mp (by simpa [r'] using h2.trans h1.symm)

/-- Steady-state periodic anti-synchronization `r⁻ (t + c) = -r⁺ t` for `γ > 0`,
`‖M‖_{op,2} < 1`. -/
theorem periodic_openLoop_neg_shift_eq_of_opNorm_lt_one {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin D)}
    (c : ℝ) (hu_shift : ∀ t : ℝ, u_neg (t + c) = -u_pos t) {T : ℝ} (hT : 0 < T)
    {r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp_pos : Function.Periodic r_pos T) (hp_neg : Function.Periodic r_neg T)
    (hr_pos : ∀ t : ℝ, HasDerivAt r_pos (openLoopField γ σ M Win u_pos t (r_pos t)) t)
    (hr_neg : ∀ t : ℝ, HasDerivAt r_neg (openLoopField γ σ M Win u_neg t (r_neg t)) t) (t : ℝ) :
    r_neg (t + c) = -r_pos t := by
  let r' : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ -r_neg (s + c)
  have hr'_per : Function.Periodic r' T := fun s ↦ by
    dsimp only [r']; rw [show s + T + c = (s + c) + T by ring, hp_neg (s + c)]
  have heq := periodic_eq_of_hasDerivAt_openLoopField_of_opNorm_lt_one hγ σ hM Win u_pos hT
    hp_pos hr'_per hr_pos (hasDerivAt_neg_shift_openLoopField γ σ M Win c hu_shift hr_neg) t
  exact neg_eq_iff_eq_neg.mp (by simpa [r'] using heq.symm)

/-- Specialized `2π`-periodic seeing-double steady-state relation `r⁻ (t + π) = -r⁺ t`. -/
theorem periodic_openLoop_seeingDouble_add_pi_neg_eq {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin 2) ℝ) (bx by_ xcen ycen : ℝ)
    {r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp_pos : Function.Periodic r_pos (2 * Real.pi))
    (hp_neg : Function.Periodic r_neg (2 * Real.pi))
    (hr_pos : ∀ t : ℝ, HasDerivAt r_pos
      (openLoopField γ σ M Win (seeingDoubleInput bx by_ xcen ycen) t (r_pos t)) t)
    (hr_neg : ∀ t : ℝ, HasDerivAt r_neg
      (openLoopField γ σ M Win (seeingDoubleInput bx by_ (-xcen) (-ycen)) t (r_neg t)) t)
    (t : ℝ) : r_neg (t + Real.pi) = -r_pos t :=
  periodic_openLoop_neg_shift_eq_of_opNorm_lt_one hγ σ hM Win Real.pi
    (seeingDoubleInput_neg_center_add_pi bx by_ xcen ycen) Real.two_pi_pos hp_pos hp_neg
    hr_pos hr_neg t

section SingleOrbitFlip

variable {K D N : ℕ} (r_pos r_neg : Fin K → EuclideanSpace ℝ (Fin N))
  (u_pos u_neg : Fin K → EuclideanSpace ℝ (Fin D)) (σ : Equiv.Perm (Fin K))
  (hr : ∀ k : Fin K, r_neg (σ k) = -r_pos k) (hu : ∀ k : Fin K, u_neg (σ k) = -u_pos k)
  {β : ℝ} (hβ : 0 < β)
include r_pos r_neg u_pos u_neg σ hr hu hβ

/-- Single-orbit `±xcen` parity for `readoutLinear (rcReadoutMatrix r u β)`. -/
theorem readoutLinear_rcReadoutMatrix_flip_eq :
    readoutLinear (rcReadoutMatrix r_neg u_neg β) =
      readoutLinear (rcReadoutMatrix r_pos u_pos β) := by
  rw [rcReadoutMatrix_def, rcReadoutMatrix_def]
  exact readoutLinear_flip_eq σ (fun k ↦ by simp [hr k, qFeature_neg_eq_toEuclideanLin]) hu hβ

/-- Single-orbit `±xcen` parity for `readoutSquare (rcReadoutMatrix r u β)`. -/
theorem readoutSquare_rcReadoutMatrix_flip_eq :
    readoutSquare (rcReadoutMatrix r_neg u_neg β) =
      -readoutSquare (rcReadoutMatrix r_pos u_pos β) := by
  rw [rcReadoutMatrix_def, rcReadoutMatrix_def]
  exact readoutSquare_flip_eq σ (fun k ↦ by simp [hr k, qFeature_neg_eq_toEuclideanLin]) hu hβ

end SingleOrbitFlip

section SeeingDoubleParity

variable {K₁ K₂ D N : ℕ} (rA_pos rA_neg : Fin K₁ → EuclideanSpace ℝ (Fin N))
  (uA_pos uA_neg : Fin K₁ → EuclideanSpace ℝ (Fin D))
  (rB_pos rB_neg : Fin K₂ → EuclideanSpace ℝ (Fin N))
  (uB_pos uB_neg : Fin K₂ → EuclideanSpace ℝ (Fin D))
  (σA : Equiv.Perm (Fin K₁)) (σB : Equiv.Perm (Fin K₂))
  (hrA : ∀ k : Fin K₁, rA_neg (σA k) = -rA_pos k) (huA : ∀ k : Fin K₁, uA_neg (σA k) = -uA_pos k)
  (hrB : ∀ k : Fin K₂, rB_neg (σB k) = -rB_pos k) (huB : ∀ k : Fin K₂, uB_neg (σB k) = -uB_pos k)
  {β : ℝ} (hβ : 0 < β)
include rA_pos rA_neg uA_pos uA_neg rB_pos rB_neg uB_pos uB_neg σA σB hrA huA hrB huB hβ

/-- Full two-attractor ridge readout conjugation under sample permutations `σA, σB`. -/
theorem rcRidgeSolution_append_flip_eq :
    rcRidgeSolution (Fin.append (qFeature ∘ rA_neg) (qFeature ∘ rB_neg))
        (Fin.append uA_neg uB_neg) β =
      -(rcRidgeSolution (Fin.append (qFeature ∘ rA_pos) (qFeature ∘ rB_pos))
        (Fin.append uA_pos uB_pos) β * blockFlipMatrix N) := by
  refine rcRidgeSolution_flip_eq (appendPerm σA σB) ?_ ?_ hβ
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [appendPerm_apply_castAdd, Fin.append_left, hrA i, qFeature_neg_eq_toEuclideanLin]
    · simp [appendPerm_apply_natAdd, Fin.append_right, hrB i, qFeature_neg_eq_toEuclideanLin]
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [appendPerm_apply_castAdd, Fin.append_left, huA i]
    · simp [appendPerm_apply_natAdd, Fin.append_right, huB i]

/-- **Seeing-double `±xcen` linear readout parity** (`(W_out^(1))_{-xcen} = (W_out^(1))_{xcen}`)
for all `β > 0`. -/
theorem readoutLinear_seeingDouble_neg_xcen_eq :
    readoutLinear (rcRidgeSolution (Fin.append (qFeature ∘ rA_neg) (qFeature ∘ rB_neg))
        (Fin.append uA_neg uB_neg) β) =
      readoutLinear (rcRidgeSolution (Fin.append (qFeature ∘ rA_pos) (qFeature ∘ rB_pos))
        (Fin.append uA_pos uB_pos) β) := by
  rw [rcRidgeSolution_append_flip_eq rA_pos rA_neg uA_pos uA_neg rB_pos rB_neg uB_pos uB_neg
    σA σB hrA huA hrB huB hβ, readoutLinear_neg_mul_blockFlipMatrix]

/-- **Seeing-double `±xcen` square readout parity**
(`(W_out^(2))_{-xcen} = -(W_out^(2))_{xcen}`) for all `β > 0`. -/
theorem readoutSquare_seeingDouble_neg_xcen_eq :
    readoutSquare (rcRidgeSolution (Fin.append (qFeature ∘ rA_neg) (qFeature ∘ rB_neg))
        (Fin.append uA_neg uB_neg) β) =
      -readoutSquare (rcRidgeSolution (Fin.append (qFeature ∘ rA_pos) (qFeature ∘ rB_pos))
        (Fin.append uA_pos uB_pos) β) := by
  rw [rcRidgeSolution_append_flip_eq rA_pos rA_neg uA_pos uA_neg rB_pos rB_neg uB_pos uB_neg
    σA σB hrA huA hrB huB hβ, readoutSquare_neg_mul_blockFlipMatrix]

end SeeingDoubleParity

private lemma periodic_neg_sample_halfShift {E : Type*} [Neg E] {m : ℕ} (hm : 0 < m)
    (t₀ : ℝ) {f_pos f_neg : ℝ → E} (hf_per : Function.Periodic f_neg (2 * Real.pi))
    (hf_shift : ∀ t : ℝ, f_neg (t + Real.pi) = -f_pos t) (k : Fin (2 * m)) :
    f_neg (t₀ + ((halfShiftPerm m k : ℕ) : ℝ) * (Real.pi / m)) =
      -f_pos (t₀ + (k : ℝ) * (Real.pi / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hk : k.1 < m
  · rw [halfShiftPerm_apply_lt hk, Nat.cast_add, add_mul, mul_div_cancel₀ _ hm0, ← add_assoc]
    exact hf_shift _
  · have hge : m ≤ k.1 := le_of_not_gt hk
    rw [halfShiftPerm_apply_ge hge, Nat.cast_sub hge, sub_mul, mul_div_cancel₀ _ hm0]
    have heq : t₀ + ((k : ℝ) * (Real.pi / m) - Real.pi) + 2 * Real.pi =
        t₀ + (k : ℝ) * (Real.pi / m) + Real.pi := by ring
    rw [← hf_per, heq]; exact hf_shift _

section UniformSampleParity
variable {m D N : ℕ} (hm : 0 < m) (t₀ : ℝ)
  {rA_pos rA_neg rB_pos rB_neg : ℝ → EuclideanSpace ℝ (Fin N)}
  {uA_pos uA_neg uB_pos uB_neg : ℝ → EuclideanSpace ℝ (Fin D)}
  (hrA_per : Function.Periodic rA_neg (2 * Real.pi))
  (huA_per : Function.Periodic uA_neg (2 * Real.pi))
  (hrB_per : Function.Periodic rB_neg (2 * Real.pi))
  (huB_per : Function.Periodic uB_neg (2 * Real.pi))
  (hrA_shift : ∀ t : ℝ, rA_neg (t + Real.pi) = -rA_pos t)
  (huA_shift : ∀ t : ℝ, uA_neg (t + Real.pi) = -uA_pos t)
  (hrB_shift : ∀ t : ℝ, rB_neg (t + Real.pi) = -rB_pos t)
  (huB_shift : ∀ t : ℝ, uB_neg (t + Real.pi) = -uB_pos t) {β : ℝ} (hβ : 0 < β)
include hm hrA_per huA_per hrB_per huB_per hrA_shift huA_shift hrB_shift huB_shift hβ

/-- Uniformly sampled `2π`-periodic `±xcen` parity for `readoutLinear`. -/
theorem readoutLinear_seeingDouble_uniform_sample_eq :
    let sample : ∀ {E : Type}, (ℝ → E) → Fin (2 * m) → E :=
      fun f k ↦ f (t₀ + (k : ℝ) * (Real.pi / m))
    readoutLinear (rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_neg) (qFeature ∘ sample rB_neg))
        (Fin.append (sample uA_neg) (sample uB_neg)) β) =
      readoutLinear (rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_pos) (qFeature ∘ sample rB_pos))
        (Fin.append (sample uA_pos) (sample uB_pos)) β) :=
  readoutLinear_seeingDouble_neg_xcen_eq _ _ _ _ _ _ _ _ (halfShiftPerm m) (halfShiftPerm m)
    (periodic_neg_sample_halfShift hm t₀ hrA_per hrA_shift)
    (periodic_neg_sample_halfShift hm t₀ huA_per huA_shift)
    (periodic_neg_sample_halfShift hm t₀ hrB_per hrB_shift)
    (periodic_neg_sample_halfShift hm t₀ huB_per huB_shift) hβ

/-- Uniformly sampled `2π`-periodic `±xcen` parity for `readoutSquare`. -/
theorem readoutSquare_seeingDouble_uniform_sample_eq :
    let sample : ∀ {E : Type}, (ℝ → E) → Fin (2 * m) → E :=
      fun f k ↦ f (t₀ + (k : ℝ) * (Real.pi / m))
    readoutSquare (rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_neg) (qFeature ∘ sample rB_neg))
        (Fin.append (sample uA_neg) (sample uB_neg)) β) =
      -readoutSquare (rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_pos) (qFeature ∘ sample rB_pos))
        (Fin.append (sample uA_pos) (sample uB_pos)) β) :=
  readoutSquare_seeingDouble_neg_xcen_eq _ _ _ _ _ _ _ _ (halfShiftPerm m) (halfShiftPerm m)
    (periodic_neg_sample_halfShift hm t₀ hrA_per hrA_shift)
    (periodic_neg_sample_halfShift hm t₀ huA_per huA_shift)
    (periodic_neg_sample_halfShift hm t₀ hrB_per hrB_shift)
    (periodic_neg_sample_halfShift hm t₀ huB_per huB_shift) hβ
end UniformSampleParity
end PlusMinusXcenParity
end Papers.arxiv_2305_05799
