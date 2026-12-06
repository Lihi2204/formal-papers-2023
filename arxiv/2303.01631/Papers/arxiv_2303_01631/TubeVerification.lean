module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear
   Systems in Uncertain Environments via Motion Primitives", arXiv:2303.01631 (v2),
   https://arxiv.org/abs/2303.01631. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.RiskContour

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Sum-of-Squares Tube Safety Verification and Quadratic Outer Approximations

This module formalizes continuous-time ellipsoidal safety tubes around polynomial nominal
trajectories and their sum-of-squares (SOS) verification certificates against non-Gaussian
uncertain polynomial obstacles from Han, Jasour, and Williams (`arXiv:2303.01631v2`):

1. **Quadratic forms and ellipsoidal tubes**: `quadForm`, nonnegativity/positivity under
   `Matrix.PosSemidef` and `Matrix.PosDef`, `quadForm_smul_one`, `ellipsoidTube`, trajectory
   membership, closedness, measurability, and Loewner monotonicity `ellipsoidTube_mono_of_le`.
2. **Trajectory-centered polynomial substitution**: `polyToTubeVar` and `tubeSubstHom` realizing
   `(x, t) ↦ (P(t) + x₀, t)` via `eval_tubeSubstHom`.
3. **Semialgebraic time-interval and ellipsoid generators**: `timeIntervalPoly` and
   `ellipsoidGenPoly` with nonnegativity equivalences on `Set.Icc t₀ tf` and
   `{x₀ | quadForm Q x₀ ≤ 1}`.
4. **SOS tube verification certificates (Theorem 2)**: `IsSOSTubeCertificate`,
   `IsBoundedDegreeSOSTubeCertificate`, Gram-matrix PSD construction, single-obstacle inclusion
   theorems `ellipsoidTube_subset_innerRiskContour_of_sos` and
   `ellipsoidTube_subset_riskContour_of_sos`, and strict-mean variants.
5. **Multi-obstacle SOS verification and union bounds**: `IsJointSOSTubeCertificate`,
   `ellipsoidTube_subset_jointInnerRiskContour_of_sos`,
   `ellipsoidTube_subset_jointRiskContour_of_sos`, and joint collision probability bounds.
6. **Quadratic outer approximation of risk contours**:
   `ellipsoidTube_subset_innerRiskContour_of_outerQuad` and
   `ellipsoidTube_subset_riskContour_of_outerQuad`.
7. **Non-vacuity witnesses and erratum counterexample**: 2D moving-disc SOS and quadratic
   outer-approximation witnesses and a counterexample to the unsigned second-moment equation.

## Source correspondence

In `arXiv:2303.01631v2`:
- Section 3.2 (`sec/method/method_2_tube_verification.tex`), Eq. (7) (line 4), Eqs. (8)--(9)
  (lines 13--20), and Theorem 2 (citing Theorem 3 of Jasour, Wang, and Williams 2021): `quadForm`,
  `ellipsoidTube`, `polyToTubeVar`, `tubeSubstHom`, `eval_tubeSubstHom`, `timeIntervalPoly`,
  `ellipsoidGenPoly`, `IsSOSTubeCertificate`, `IsBoundedDegreeSOSTubeCertificate`,
  `ellipsoidTube_subset_innerRiskContour_of_sos`, `ellipsoidTube_subset_riskContour_of_sos`,
  `IsJointSOSTubeCertificate`, `ellipsoidTube_subset_jointInnerRiskContour_of_sos`,
  `ellipsoidTube_subset_jointRiskContour_of_sos`.
- Section 4.2 (`sec/experiments.tex`, line 122, Figure 5):
  `ellipsoidTube_subset_innerRiskContour_of_outerQuad`,
  `ellipsoidTube_subset_riskContour_of_outerQuad`.

## Formalization notes

- In `sec/method/method_2_tube_verification.tex`
  (`arXiv:2303.01631v2`), the second equation (Eq. (9), lines 17--20) of Theorem 2 writes
  $$P_{2i}(\mathcal{P}(t)+\hat{\mathbf{x}}_0,t) = \sigma_{3i}(t,\hat{\mathbf{x}}_0) +
    \sigma_{4i}(t,\hat{\mathbf{x}}_0)(t-t_0)(t_f-t) +
    \sigma_{5i}(t,\hat{\mathbf{x}}_0)(1-\hat{\mathbf{x}}_0^T Q \hat{\mathbf{x}}_0),$$
  omitting the minus sign on $P_{2i} = E[g_i]$ (where $g_i = -p_i$). Because SOS multipliers
  certify nonnegativity on $[t_0, t_f] \times \{\hat{\mathbf{x}}_0 : \hat{\mathbf{x}}_0^T Q
  \hat{\mathbf{x}}_0 \leq 1\}$, the unnegated equation implies $P_{2i} = E[g_i] \geq 0$ (placing
  the tube inside the mean obstacle) rather than the risk-contour condition $P_{2i} = E[g_i] \leq
  0$ of Eq. (5). Replacing $P_{2i}$ by $-P_{2i}$ on the left-hand side (as in
  `IsSOSTubeCertificate`) restores soundness; `erratum_unsigned_sos_tube_counterexample` exhibits a
  2D disc tube satisfying the unnegated equations whose collision probability is $1 > \Delta$.
-/

public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Quadratic Forms and Ellipsoidal Tubes -/

section EllipsoidalTubes

/-- Real quadratic form `v ↦ vᵀ Q v` on `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct v.ofLp (Q *ᵥ v.ofLp)

/-- Definitional characterization of `quadForm`. -/
theorem quadForm_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q v = dotProduct v.ofLp (Q *ᵥ v.ofLp) := by rfl

/-- Double-sum coordinate expansion of `quadForm Q v`. -/
theorem quadForm_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    quadForm Q v = ∑ i : Fin n, ∑ j : Fin n, Q i j * v i * v j := by
  rw [quadForm_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change v i * (Q i j * v j) = Q i j * v i * v j; ring

/-- Evaluating `quadForm Q` at `0` yields `0`. -/
@[simp, grind =] lemma quadForm_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadForm Q 0 = 0 := by simp [quadForm_def]

/-- Evaluating `quadForm` at the zero matrix yields `0`. -/
@[simp, grind =] lemma quadForm_zero_matrix {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    quadForm (0 : Matrix (Fin n) (Fin n) ℝ) v = 0 := by simp [quadForm_def]

/-- Negating the vector argument leaves `quadForm Q v` invariant. -/
@[simp, grind =] lemma quadForm_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : quadForm Q (-v) = quadForm Q v := by
  simp [quadForm_def, Matrix.mulVec_neg]

/-- Quadratic homogeneity of `quadForm Q` under scalar multiplication. -/
theorem quadForm_smul {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : quadForm Q (c • v) = c ^ 2 * quadForm Q v := by
  simp only [quadForm_eq_sum, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Quadratic form of the identity matrix equals the squared Euclidean norm. -/
@[simp, grind =] lemma quadForm_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) v = ‖v‖ ^ 2 := by
  rw [quadForm_def, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) v]
  simp [dotProduct, sq]

/-- Quadratic form of a scalar multiple of the identity matrix `c • 1`. -/
theorem quadForm_smul_one {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) v = c * ‖v‖ ^ 2 := by
  rw [quadForm_eq_sum, PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.one_apply, sq, mul_assoc]

/-- Additivity of `quadForm` in the matrix argument. -/
theorem quadForm_add_matrix {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : quadForm (Q₁ + Q₂) v = quadForm Q₁ v + quadForm Q₂ v := by
  simp [quadForm_def, Matrix.add_mulVec, dotProduct_add]

/-- Subtraction of `quadForm` in the matrix argument. -/
theorem quadForm_sub_matrix {n : ℕ} (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : quadForm (Q₁ - Q₂) v = quadForm Q₁ v - quadForm Q₂ v := by
  simp [quadForm_def, Matrix.sub_mulVec, dotProduct_sub]

/-- Nonnegativity of `quadForm Q` for any positive semidefinite matrix `Q`. -/
theorem quadForm_nonneg_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadForm Q v := by
  simpa [quadForm_def] using hQ.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of `quadForm Q` on nonzero vectors for any positive definite matrix `Q`. -/
theorem quadForm_pos_of_posDef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : 0 < quadForm Q v := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  simpa [quadForm_def] using hQ.dotProduct_mulVec_pos hv'

/-- Continuity of `v ↦ quadForm Q v` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadForm {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadForm Q) := by
  have heq : quadForm Q = fun v : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n, Q i j * v i * v j := by ext v; exact quadForm_eq_sum Q v
  rw [heq]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).mul
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)

/-- Ellipsoidal tube cross-section `{x | quadForm Q (x - evalPolyTraj traj t) ≤ 1}` centered
at the nominal trajectory `traj` at time `t` with shape matrix `Q`. -/
@[nolint defsWithUnderscore]
noncomputable def ellipsoidTube {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | quadForm Q (x - evalPolyTraj traj t) ≤ 1}

/-- Definitional characterization of `ellipsoidTube`. -/
theorem ellipsoidTube_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) :
    ellipsoidTube Q traj t = {x | quadForm Q (x - evalPolyTraj traj t) ≤ 1} := by rfl

/-- Membership characterization for `ellipsoidTube`. -/
@[simp, grind =] lemma mem_ellipsoidTube_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ellipsoidTube Q traj t ↔ quadForm Q (x - evalPolyTraj traj t) ≤ 1 := by rfl

/-- The nominal trajectory point `evalPolyTraj traj t` always belongs to `ellipsoidTube`. -/
theorem evalPolyTraj_mem_ellipsoidTube {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) : evalPolyTraj traj t ∈ ellipsoidTube Q traj t := by simp

/-- Every ellipsoidal tube cross-section `ellipsoidTube Q traj t` is closed in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_ellipsoidTube {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) : IsClosed (ellipsoidTube Q traj t) :=
  isClosed_le ((continuous_quadForm Q).comp (continuous_id.sub continuous_const)) continuous_const

/-- Every ellipsoidal tube cross-section `ellipsoidTube Q traj t` is Borel measurable. -/
theorem measurableSet_ellipsoidTube {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (t : ℝ) : MeasurableSet (ellipsoidTube Q traj t) :=
  (isClosed_ellipsoidTube Q traj t).measurableSet

/-- Antitonicity of `ellipsoidTube` in the Loewner matrix order `Q₁ ≤ Q₂`. -/
theorem ellipsoidTube_mono_of_le {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q₁ ≤ Q₂) (traj : PolyTrajectory n) (t : ℝ) :
    ellipsoidTube Q₂ traj t ⊆ ellipsoidTube Q₁ traj t := by
  intro x hx; rw [mem_ellipsoidTube_iff] at hx ⊢
  have hdiff : 0 ≤ quadForm (Q₂ - Q₁) (x - evalPolyTraj traj t) :=
    quadForm_nonneg_of_posSemidef (Matrix.le_iff.mp hQ) _
  rw [quadForm_sub_matrix] at hdiff; linarith

/-- Positive-semidefinite difference formulation of `ellipsoidTube_mono_of_le`. -/
theorem ellipsoidTube_mono_of_posSemidef {n : ℕ} {Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : (Q₂ - Q₁).PosSemidef) (traj : PolyTrajectory n) (t : ℝ) :
    ellipsoidTube Q₂ traj t ⊆ ellipsoidTube Q₁ traj t :=
  ellipsoidTube_mono_of_le (Matrix.le_iff.mpr hQ) traj t

/-- Membership characterization for an isotropic tube `ellipsoidTube (c • 1) traj t`. -/
theorem mem_ellipsoidTube_smul_one_iff {n : ℕ} (c : ℝ) (traj : PolyTrajectory n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ellipsoidTube (c • (1 : Matrix (Fin n) (Fin n) ℝ)) traj t ↔
      c * ‖x - evalPolyTraj traj t‖ ^ 2 ≤ 1 := by
  rw [mem_ellipsoidTube_iff, quadForm_smul_one]

/-- Euclidean ball characterization for `ellipsoidTube ((r ^ 2)⁻¹ • 1) traj t` when `0 < r`. -/
theorem mem_ellipsoidTube_inv_sq_smul_one_iff {n : ℕ} {r : ℝ} (hr : 0 < r)
    (traj : PolyTrajectory n) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ellipsoidTube ((r ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) traj t ↔
      ‖x - evalPolyTraj traj t‖ ≤ r := by
  rw [mem_ellipsoidTube_smul_one_iff, inv_mul_le_one₀ (sq_pos_of_pos hr)]
  exact sq_le_sq₀ (norm_nonneg _) hr.le

end EllipsoidalTubes

/-! ### 2. Trajectory-Centered Polynomial Substitution -/

section TubeSubstitution

/-- Polynomial ring `ℝ[t, x₀]` for semialgebraic SOS certificate multipliers in scalar time
(`Unit`) and tube deviation state (`Fin n`). -/
@[nolint defsWithUnderscore]
abbrev TubeSOSPoly (n : ℕ) : Type := MvPolynomial (Unit ⊕ Fin n) ℝ

/-- Embeds a univariate time polynomial `q : Polynomial ℝ` into `MvPolynomial (Unit ⊕ Fin n) ℝ`
as a polynomial in the time variable `Sum.inl ()`. -/
@[nolint defsWithUnderscore]
noncomputable def polyToTubeVar {n : ℕ} (q : Polynomial ℝ) : MvPolynomial (Unit ⊕ Fin n) ℝ :=
  Polynomial.aeval (MvPolynomial.X (Sum.inl ())) q

/-- Definitional characterization of `polyToTubeVar`. -/
theorem polyToTubeVar_def {n : ℕ} (q : Polynomial ℝ) :
    polyToTubeVar (n := n) q = Polynomial.aeval (MvPolynomial.X (Sum.inl ())) q := by rfl

/-- Evaluating `polyToTubeVar q` at `(f, x₀)` equals `q.eval (f ())`. -/
@[simp, grind =] lemma eval_polyToTubeVar_fn {n : ℕ} (q : Polynomial ℝ) (f : Unit → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim f x₀) (polyToTubeVar (n := n) q) = q.eval (f ()) := by
  rw [polyToTubeVar_def]
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | monomial k a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

/-- Evaluating `polyToTubeVar q` at `(t, x₀)` equals `q.eval t`. -/
lemma eval_polyToTubeVar {n : ℕ} (q : Polynomial ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim (fun _ ↦ t) x₀) (polyToTubeVar (n := n) q) = q.eval t :=
  eval_polyToTubeVar_fn q (fun _ ↦ t) x₀

/-- `ℝ`-algebra homomorphism substituting `(x, t) ↦ (evalPolyTraj traj t + x₀, t)` into a
state-time polynomial `P : MvPolynomial (Fin n ⊕ Unit) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def tubeSubstHom {n : ℕ} (traj : PolyTrajectory n) :
    MvPolynomial (Fin n ⊕ Unit) ℝ →ₐ[ℝ] MvPolynomial (Unit ⊕ Fin n) ℝ :=
  MvPolynomial.aeval (Sum.elim
    (fun i : Fin n ↦ polyToTubeVar (traj i) + MvPolynomial.X (Sum.inr i))
    (fun _ : Unit ↦ MvPolynomial.X (Sum.inl ())))

/-- Definitional characterization of `tubeSubstHom`. -/
theorem tubeSubstHom_def {n : ℕ} (traj : PolyTrajectory n) :
    tubeSubstHom traj = MvPolynomial.aeval (Sum.elim
      (fun i : Fin n ↦ polyToTubeVar (traj i) + MvPolynomial.X (Sum.inr i))
      (fun _ : Unit ↦ MvPolynomial.X (Sum.inl ()))) := by rfl

/-- Image of a constant polynomial under `tubeSubstHom`. -/
@[grind =] lemma tubeSubstHom_C {n : ℕ} (traj : PolyTrajectory n) (r : ℝ) :
    tubeSubstHom traj (MvPolynomial.C r) = MvPolynomial.C r := AlgHom.commutes _ r

/-- Image of a state coordinate variable under `tubeSubstHom`. -/
@[simp, grind =] lemma tubeSubstHom_X_state {n : ℕ} (traj : PolyTrajectory n) (i : Fin n) :
    tubeSubstHom traj (MvPolynomial.X (Sum.inl i)) =
      polyToTubeVar (traj i) + MvPolynomial.X (Sum.inr i) := by simp [tubeSubstHom_def]

/-- Image of the time variable under `tubeSubstHom`. -/
@[simp, grind =] lemma tubeSubstHom_X_time {n : ℕ} (traj : PolyTrajectory n) (u : Unit) :
    tubeSubstHom traj (MvPolynomial.X (Sum.inr u)) = MvPolynomial.X (Sum.inl ()) := by
  simp [tubeSubstHom_def]

/-- Evaluation identity for `tubeSubstHom`: evaluating `tubeSubstHom traj P` at `(t, x₀)` equals
`evalStateTimePoly P (evalPolyTraj traj t + x₀) t`. -/
theorem eval_tubeSubstHom {n : ℕ} (traj : PolyTrajectory n) (P : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim (fun _ ↦ t) x₀) (tubeSubstHom traj P) =
      evalStateTimePoly P (evalPolyTraj traj t + x₀) t := by
  let φ₁ : MvPolynomial (Fin n ⊕ Unit) ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval (Sum.elim (fun _ : Unit ↦ t) x₀)).comp (tubeSubstHom traj)
  let φ₂ : MvPolynomial (Fin n ⊕ Unit) ℝ →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval (Sum.elim (evalPolyTraj traj t + x₀) (fun _ : Unit ↦ t))
  have heq : φ₁ = φ₂ := by
    apply MvPolynomial.algHom_ext; rintro (i | u) <;> simp [φ₁, φ₂, evalPolyTraj_apply]
  simpa [φ₁, φ₂, evalStateTimePoly_def, MvPolynomial.coe_aeval_eq_eval] using
    DFunLike.congr_fun heq P

end TubeSubstitution

/-! ### 3. Time-Interval and Ellipsoid Generator Polynomials -/

section GeneratorPolynomials

/-- Semialgebraic time-interval generator `(t - t₀) * (tf - t)` in
`MvPolynomial (Unit ⊕ Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def timeIntervalPoly {n : ℕ} (t₀ tf : ℝ) : MvPolynomial (Unit ⊕ Fin n) ℝ :=
  (MvPolynomial.X (Sum.inl ()) - MvPolynomial.C t₀) *
    (MvPolynomial.C tf - MvPolynomial.X (Sum.inl ()))

/-- Definitional characterization of `timeIntervalPoly`. -/
theorem timeIntervalPoly_def {n : ℕ} (t₀ tf : ℝ) :
    timeIntervalPoly (n := n) t₀ tf = (MvPolynomial.X (Sum.inl ()) - MvPolynomial.C t₀) *
      (MvPolynomial.C tf - MvPolynomial.X (Sum.inl ())) := by rfl

/-- Pointwise evaluation of `timeIntervalPoly t₀ tf` at `(f, x₀)`. -/
@[simp, grind =] lemma eval_timeIntervalPoly_fn {n : ℕ} (t₀ tf : ℝ) (f : Unit → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim f x₀) (timeIntervalPoly (n := n) t₀ tf) =
      (f () - t₀) * (tf - f ()) := by simp [timeIntervalPoly_def]

/-- Pointwise evaluation of `timeIntervalPoly t₀ tf` at `(t, x₀)`. -/
lemma eval_timeIntervalPoly {n : ℕ} (t₀ tf t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim (fun _ ↦ t) x₀) (timeIntervalPoly (n := n) t₀ tf) =
      (t - t₀) * (tf - t) := eval_timeIntervalPoly_fn t₀ tf (fun _ ↦ t) x₀

/-- Nonnegativity of `timeIntervalPoly t₀ tf` on `t ∈ Set.Icc t₀ tf`. -/
theorem eval_timeIntervalPoly_nonneg {n : ℕ} {t₀ tf t : ℝ} (ht : t ∈ Set.Icc t₀ tf)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ MvPolynomial.eval (Sum.elim (fun _ ↦ t) x₀) (timeIntervalPoly (n := n) t₀ tf) := by
  rw [eval_timeIntervalPoly]; exact mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)

/-- Semialgebraic ellipsoid generator `1 - x₀ᵀ Q x₀` in `MvPolynomial (Unit ⊕ Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def ellipsoidGenPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Unit ⊕ Fin n) ℝ :=
  1 - ∑ i : Fin n, ∑ j : Fin n,
    MvPolynomial.C (Q i j) * MvPolynomial.X (Sum.inr i) * MvPolynomial.X (Sum.inr j)

/-- Definitional characterization of `ellipsoidGenPoly`. -/
theorem ellipsoidGenPoly_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ellipsoidGenPoly Q = 1 - ∑ i : Fin n, ∑ j : Fin n,
      MvPolynomial.C (Q i j) * MvPolynomial.X (Sum.inr i) * MvPolynomial.X (Sum.inr j) := by rfl

/-- Pointwise evaluation of `ellipsoidGenPoly Q` at `(f, x₀)`. -/
@[simp, grind =] lemma eval_ellipsoidGenPoly_fn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (f : Unit → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim f x₀) (ellipsoidGenPoly Q) = 1 - quadForm Q x₀ := by
  rw [ellipsoidGenPoly_def, quadForm_eq_sum]; simp

/-- Pointwise evaluation of `ellipsoidGenPoly Q` at `(t, x₀)`. -/
lemma eval_ellipsoidGenPoly {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (Sum.elim (fun _ ↦ t) x₀) (ellipsoidGenPoly Q) = 1 - quadForm Q x₀ :=
  eval_ellipsoidGenPoly_fn Q (fun _ ↦ t) x₀

/-- Equivalence between nonnegativity of `ellipsoidGenPoly Q` at `(t, x₀)` and
`quadForm Q x₀ ≤ 1`. -/
theorem eval_ellipsoidGenPoly_nonneg_iff {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ MvPolynomial.eval (Sum.elim (fun _ ↦ t) x₀) (ellipsoidGenPoly Q) ↔
      quadForm Q x₀ ≤ 1 := by rw [eval_ellipsoidGenPoly, sub_nonneg]

/-- Nonnegativity of `ellipsoidGenPoly Q` at offset `x - evalPolyTraj traj t` when
`x ∈ ellipsoidTube Q traj t`. -/
theorem eval_ellipsoidGenPoly_sub_nonneg_of_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ellipsoidTube Q traj t) :
    0 ≤ MvPolynomial.eval (Sum.elim (fun _ ↦ t) (x - evalPolyTraj traj t))
      (ellipsoidGenPoly Q) :=
  (eval_ellipsoidGenPoly_nonneg_iff Q t (x - evalPolyTraj traj t)).mpr
    ((mem_ellipsoidTube_iff Q traj t x).mp hx)

end GeneratorPolynomials

/-! ### 4. SOS Tube Verification Certificates and Risk-Contour Inclusion -/

section SOSTubeVerification

/-- Sum-of-squares (SOS) tube verification certificate for state-time moment polynomials
`(P₁, P₂)` along nominal trajectory `traj`, shape matrix `Q`, risk bound `Δ`, and time interval
`[t₀, tf]`. -/
@[nolint defsWithUnderscore]
def IsSOSTubeCertificate {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) : Prop :=
  ∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ,
    IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧ IsSumSq σ₄ ∧ IsSumSq σ₅ ∧
    tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
      σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q ∧
    -tubeSubstHom traj P₂ = σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q

/-- Definitional characterization of `IsSOSTubeCertificate`. -/
theorem isSOSTubeCertificate_def {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf =
      (∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ,
        IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧ IsSumSq σ₄ ∧ IsSumSq σ₅ ∧
        tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
          σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q ∧
        -tubeSubstHom traj P₂ =
          σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q) := by rfl

/-- Equivalence characterization of `IsSOSTubeCertificate`. -/
@[simp, grind =] lemma isSOSTubeCertificate_iff {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf ↔
      ∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ,
        IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧ IsSumSq σ₄ ∧ IsSumSq σ₅ ∧
        tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
          σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q ∧
        -tubeSubstHom traj P₂ =
          σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q := by rfl

/-- Bounded-degree SOS tube verification certificate of half-degree at most `d`. -/
@[nolint defsWithUnderscore]
def IsBoundedDegreeSOSTubeCertificate (d : ℕ) {n : ℕ}
    (P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) : Prop :=
  ∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ,
    Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₀ ∧
    Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₁ ∧
    Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₂ ∧
    Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₃ ∧
    Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₄ ∧
    Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₅ ∧
    tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
      σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q ∧
    -tubeSubstHom traj P₂ = σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q

/-- Definitional characterization of `IsBoundedDegreeSOSTubeCertificate`. -/
theorem isBoundedDegreeSOSTubeCertificate_def (d : ℕ) {n : ℕ}
    (P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsBoundedDegreeSOSTubeCertificate d P₁ P₂ Q traj Δ t₀ tf =
      (∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ,
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₀ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₁ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₂ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₃ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₄ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₅ ∧
        tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
          σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q ∧
        -tubeSubstHom traj P₂ =
          σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q) := by rfl

/-- Equivalence characterization of `IsBoundedDegreeSOSTubeCertificate`. -/
@[simp, grind =] lemma isBoundedDegreeSOSTubeCertificate_iff (d : ℕ) {n : ℕ}
    (P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsBoundedDegreeSOSTubeCertificate d P₁ P₂ Q traj Δ t₀ tf ↔
      ∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ,
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₀ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₁ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₂ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₃ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₄ ∧
        Optimization.SumOfSquares.IsBoundedDegreeSOS d σ₅ ∧
        tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
          σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q ∧
        -tubeSubstHom traj P₂ =
          σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q := by rfl

/-- Every bounded-degree SOS tube certificate induces an `IsSOSTubeCertificate`. -/
theorem IsBoundedDegreeSOSTubeCertificate.isSOSTubeCertificate {d n : ℕ}
    {P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {Δ t₀ tf : ℝ}
    (h : IsBoundedDegreeSOSTubeCertificate d P₁ P₂ Q traj Δ t₀ tf) :
    IsSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf := by
  obtain ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅, h₀, h₁, h₂, h₃, h₄, h₅, eq₁, eq₂⟩ := h
  exact ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅,
    h₀.isSumSq, h₁.isSumSq, h₂.isSumSq, h₃.isSumSq, h₄.isSumSq, h₅.isSumSq, eq₁, eq₂⟩

/-- Monotonicity of `IsBoundedDegreeSOSTubeCertificate` in the half-degree bound `d`. -/
theorem IsBoundedDegreeSOSTubeCertificate.mono {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂)
    {P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {Δ t₀ tf : ℝ}
    (h : IsBoundedDegreeSOSTubeCertificate d₁ P₁ P₂ Q traj Δ t₀ tf) :
    IsBoundedDegreeSOSTubeCertificate d₂ P₁ P₂ Q traj Δ t₀ tf := by
  obtain ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅, h₀, h₁, h₂, h₃, h₄, h₅, eq₁, eq₂⟩ := h
  exact ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅,
    h₀.mono hd, h₁.mono hd, h₂.mono hd, h₃.mono hd, h₄.mono hd, h₅.mono hd, eq₁, eq₂⟩

/-- Semidefinite Gram-matrix construction of a bounded-degree SOS tube certificate. -/
theorem isBoundedDegreeSOSTubeCertificate_of_posSemidef (d : ℕ) {n : ℕ}
    {P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {Δ t₀ tf : ℝ}
    {G₀ G₁ G₂ G₃ G₄ G₅ :
      Matrix (Optimization.SumOfSquares.BoundedDegreeIndex (Unit ⊕ Fin n) d)
        (Optimization.SumOfSquares.BoundedDegreeIndex (Unit ⊕ Fin n) d) ℝ}
    (hG₀ : G₀.PosSemidef) (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef)
    (hG₃ : G₃.PosSemidef) (hG₄ : G₄.PosSemidef) (hG₅ : G₅.PosSemidef)
    (eq₁ : tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - Δ) * tubeSubstHom traj P₁ =
      Optimization.SumOfSquares.gramPoly G₀ +
        Optimization.SumOfSquares.gramPoly G₁ * timeIntervalPoly t₀ tf +
        Optimization.SumOfSquares.gramPoly G₂ * ellipsoidGenPoly Q)
    (eq₂ : -tubeSubstHom traj P₂ =
      Optimization.SumOfSquares.gramPoly G₃ +
        Optimization.SumOfSquares.gramPoly G₄ * timeIntervalPoly t₀ tf +
        Optimization.SumOfSquares.gramPoly G₅ * ellipsoidGenPoly Q) :
    IsBoundedDegreeSOSTubeCertificate d P₁ P₂ Q traj Δ t₀ tf :=
  ⟨_, _, _, _, _, _,
    Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hG₀,
    Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hG₁,
    Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hG₂,
    Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hG₃,
    Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hG₄,
    Optimization.SumOfSquares.isBoundedDegreeSOS_gramPoly_of_posSemidef hG₅, eq₁, eq₂⟩

private lemma eval_quadraticModule_gen_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {t₀ tf t : ℝ} (ht : t ∈ Set.Icc t₀ tf)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ellipsoidTube Q traj t)
    (σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin n) ℝ) (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂) :
    0 ≤ MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ t) (x - evalPolyTraj traj t))
      (σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q) := by
  rw [map_add, map_mul, map_mul]
  exact add_nonneg
    (mul_nonneg (MvPolynomial.isSumSq_eval_nonneg hσ₁ _)
      (eval_timeIntervalPoly_nonneg ht (x - evalPolyTraj traj t)))
    (mul_nonneg (MvPolynomial.isSumSq_eval_nonneg hσ₂ _)
      (eval_ellipsoidGenPoly_sub_nonneg_of_mem hx))

/-- Quadratic-module Putinar soundness on an ellipsoidal tube: if `tubeSubstHom traj R` lies in
the quadratic module generated by `timeIntervalPoly t₀ tf` and `ellipsoidGenPoly Q`, then
`0 ≤ evalStateTimePoly R x t` for all `t ∈ Set.Icc t₀ tf` and `x ∈ ellipsoidTube Q traj t`. -/
theorem evalStateTimePoly_nonneg_on_ellipsoidTube_of_sos {n : ℕ}
    (R : MvPolynomial (Fin n ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n)
    (t₀ tf : ℝ) (σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin n) ℝ) (hσ₀ : IsSumSq σ₀)
    (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂)
    (hcert : tubeSubstHom traj R = σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t, 0 ≤ evalStateTimePoly R x t := by
  intro t ht x hx
  have hev := congrArg
    (MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ t) (x - evalPolyTraj traj t))) hcert
  rw [eval_tubeSubstHom, add_sub_cancel, add_assoc, map_add] at hev
  have h0 : 0 ≤ MvPolynomial.eval
      (Sum.elim (fun _ : Unit ↦ t) (x - evalPolyTraj traj t)) σ₀ :=
    MvPolynomial.isSumSq_eval_nonneg hσ₀ _
  have hsum := add_nonneg h0 (eval_quadraticModule_gen_nonneg ht hx σ₁ σ₂ hσ₁ hσ₂)
  rwa [← hev] at hsum

/-- Strict quadratic-module soundness when the constant-multiplier SOS term `σ₀` is strictly
positive on `Set.Icc t₀ tf × ellipsoidTube`. -/
theorem evalStateTimePoly_pos_on_ellipsoidTube_of_sos {n : ℕ}
    (R : MvPolynomial (Fin n ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n)
    (t₀ tf : ℝ) (σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin n) ℝ)
    (hσ₀ : ∀ t ∈ Set.Icc t₀ tf, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      quadForm Q x₀ ≤ 1 → 0 < MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ t) x₀) σ₀)
    (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂)
    (hcert : tubeSubstHom traj R = σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t, 0 < evalStateTimePoly R x t := by
  intro t ht x hx
  have hev := congrArg
    (MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ t) (x - evalPolyTraj traj t))) hcert
  rw [eval_tubeSubstHom, add_sub_cancel, add_assoc, map_add] at hev
  have h0 := hσ₀ t ht (x - evalPolyTraj traj t) ((mem_ellipsoidTube_iff Q traj t x).mp hx)
  have hsum := add_pos_of_pos_of_nonneg h0 (eval_quadraticModule_gen_nonneg ht hx σ₁ σ₂ hσ₁ hσ₂)
  rwa [← hev] at hsum

private lemma momentPoly_ineq_of_isSOSTubeCertificate {n : ℕ}
    {P₁ P₂ : MvPolynomial (Fin n ⊕ Unit) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {Δ t₀ tf : ℝ} (hsos : IsSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf) :
    ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly P₂ x t ≤ 0 ∧
      (1 - Δ) * evalStateTimePoly P₁ x t ≤ evalStateTimePoly P₂ x t ^ 2 := by
  obtain ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅, h₀, h₁, h₂, h₃, h₄, h₅, eq₁, eq₂⟩ := hsos
  have hnonneg₁ := evalStateTimePoly_nonneg_on_ellipsoidTube_of_sos
    (P₂ ^ 2 - MvPolynomial.C (1 - Δ) * P₁) Q traj t₀ tf σ₀ σ₁ σ₂ h₀ h₁ h₂
    (by simpa [map_sub, map_pow, map_mul] using eq₁)
  have hnonneg₂ := evalStateTimePoly_nonneg_on_ellipsoidTube_of_sos
    (-P₂) Q traj t₀ tf σ₃ σ₄ σ₅ h₃ h₄ h₅ (by simpa [map_neg] using eq₂)
  intro t ht x hx
  have hA := hnonneg₁ t ht x hx
  have hB := hnonneg₂ t ht x hx
  simp only [evalStateTimePoly_sub, evalStateTimePoly_pow, evalStateTimePoly_mul,
    evalStateTimePoly_C, evalStateTimePoly_neg] at hA hB
  exact ⟨by linarith, by linarith⟩

section SingleObstacleTheorems
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (μ : Measure Ω) (w : Ω → Fin d → ℝ)
  (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (traj : PolyTrajectory n) (Δ t₀ tf : ℝ)

/-- **SOS Tube Verification for Inner Risk Contours**: if `(secondMomentPoly μ w p,
firstMomentPoly μ w p)` admits an `IsSOSTubeCertificate` on `[t₀, tf]` with shape matrix `Q`
and `0 < evalStateTimePoly (secondMomentPoly μ w p) x t` throughout the tube, then
`ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t` for all `t ∈ Set.Icc t₀ tf`. -/
theorem ellipsoidTube_subset_innerRiskContour_of_sos
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hsos : IsSOSTubeCertificate (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf)
    (hpos : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ w p) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t := by
  have hineq := momentPoly_ineq_of_isSOSTubeCertificate hsos
  intro t ht x hx
  obtain ⟨hmean, hsq⟩ := hineq t ht x hx
  exact (mem_innerRiskContour_iff_momentPoly μ w p Δ t x hmom).mpr ⟨hmean, hpos t ht x hx, hsq⟩

/-- **SOS Tube Verification for Exact Risk Contours**: under finite noise moments up to order
`2 * p.totalDegree`, an `IsSOSTubeCertificate` together with second-moment positivity certifies
`ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t` for all `t ∈ Set.Icc t₀ tf`. -/
theorem ellipsoidTube_subset_riskContour_of_sos [IsProbabilityMeasure μ]
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hsos : IsSOSTubeCertificate (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf)
    (hpos : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ w p) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t :=
  fun t ht ↦ (ellipsoidTube_subset_innerRiskContour_of_sos μ w p Q traj Δ t₀ tf hmom hsos hpos t
    ht).trans (innerRiskContour_subset_riskContour_of_moments hmom)

/-- Bounded-degree SOS tube verification for inner risk contours. -/
theorem ellipsoidTube_subset_innerRiskContour_of_boundedDegreeSOS {deg : ℕ}
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hsos : IsBoundedDegreeSOSTubeCertificate deg
      (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf)
    (hpos : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ w p) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t :=
  ellipsoidTube_subset_innerRiskContour_of_sos μ w p Q traj Δ t₀ tf hmom
    hsos.isSOSTubeCertificate hpos

/-- Bounded-degree SOS tube verification for exact risk contours. -/
theorem ellipsoidTube_subset_riskContour_of_boundedDegreeSOS [IsProbabilityMeasure μ] {deg : ℕ}
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hsos : IsBoundedDegreeSOSTubeCertificate deg
      (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf)
    (hpos : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ w p) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t :=
  ellipsoidTube_subset_riskContour_of_sos μ w p Q traj Δ t₀ tf hmom
    hsos.isSOSTubeCertificate hpos

/-- **Strict-Mean SOS Tube Verification for Inner Risk Contours**: when the first-moment
polynomial is strictly negative on the tube, second-moment positivity holds automatically
from `Var[g] = E[g ^ 2] - E[g] ^ 2 ≥ 0`. -/
theorem ellipsoidTube_subset_innerRiskContour_of_sos_strict [IsProbabilityMeasure μ]
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hsos : IsSOSTubeCertificate (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf)
    (hneg : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly (firstMomentPoly μ w p) x t < 0) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t := by
  have hineq := momentPoly_ineq_of_isSOSTubeCertificate hsos
  intro t ht x hx
  exact mem_innerRiskContour_of_momentPoly_neg μ w p Δ t x hmom (hneg t ht x hx) (hineq t ht x hx).2

/-- **Strict-Mean SOS Tube Verification for Exact Risk Contours**. -/
theorem ellipsoidTube_subset_riskContour_of_sos_strict [IsProbabilityMeasure μ]
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (hsos : IsSOSTubeCertificate (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf)
    (hneg : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly (firstMomentPoly μ w p) x t < 0) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t :=
  fun t ht ↦ (ellipsoidTube_subset_innerRiskContour_of_sos_strict
    μ w p Q traj Δ t₀ tf hmom hsos hneg t ht).trans
    (innerRiskContour_subset_riskContour_of_moments hmom)

/-- Strict-multiplier SOS tube verification: when the multiplier `σ₃` in `-tubeSubstHom traj P₂ =
σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q` evaluates strictly positively on
`Set.Icc t₀ tf × {x₀ | quadForm Q x₀ ≤ 1}`, the strict-mean condition holds automatically. -/
theorem ellipsoidTube_subset_innerRiskContour_of_sos_pos_multiplier [IsProbabilityMeasure μ]
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin n) ℝ)
    (hσ₀ : IsSumSq σ₀) (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂)
    (hσ₃ : IsSumSq σ₃) (hσ₄ : IsSumSq σ₄) (hσ₅ : IsSumSq σ₅)
    (hσ₃_pos : ∀ t ∈ Set.Icc t₀ tf, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      quadForm Q x₀ ≤ 1 → 0 < MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ t) x₀) σ₃)
    (eq₁ : tubeSubstHom traj (firstMomentPoly μ w p) ^ 2 -
        MvPolynomial.C (1 - Δ) * tubeSubstHom traj (secondMomentPoly μ w p) =
      σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q)
    (eq₂ : -tubeSubstHom traj (firstMomentPoly μ w p) =
      σ₃ + σ₄ * timeIntervalPoly t₀ tf + σ₅ * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t := by
  have hsos : IsSOSTubeCertificate
      (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj Δ t₀ tf :=
    ⟨σ₀, σ₁, σ₂, σ₃, σ₄, σ₅, hσ₀, hσ₁, hσ₂, hσ₃, hσ₄, hσ₅, eq₁, eq₂⟩
  have hpos := evalStateTimePoly_pos_on_ellipsoidTube_of_sos
    (-firstMomentPoly μ w p) Q traj t₀ tf σ₃ σ₄ σ₅ hσ₃_pos hσ₄ hσ₅
    (by simpa [map_neg] using eq₂)
  have hneg : ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly (firstMomentPoly μ w p) x t < 0 := fun t ht x hx ↦ by
    have hp := hpos t ht x hx; rw [evalStateTimePoly_neg] at hp; linarith
  exact ellipsoidTube_subset_innerRiskContour_of_sos_strict μ w p Q traj Δ t₀ tf hmom hsos hneg

end SingleObstacleTheorems

end SOSTubeVerification

/-! ### 5. Multi-Obstacle SOS Tube Verification -/

section JointSOSTubeVerification

/-- Joint SOS tube verification certificate across `M` uncertain obstacles. -/
@[nolint defsWithUnderscore]
def IsJointSOSTubeCertificate {M n : ℕ} (P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) : Prop :=
  ∀ i : Fin M, IsSOSTubeCertificate (P₁ i) (P₂ i) Q traj Δ t₀ tf

/-- Definitional characterization of `IsJointSOSTubeCertificate`. -/
theorem isJointSOSTubeCertificate_def {M n : ℕ} (P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsJointSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf =
      (∀ i : Fin M, IsSOSTubeCertificate (P₁ i) (P₂ i) Q traj Δ t₀ tf) := by rfl

/-- Equivalence characterization of `IsJointSOSTubeCertificate`. -/
@[simp, grind =] lemma isJointSOSTubeCertificate_iff {M n : ℕ}
    (P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsJointSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf ↔
      ∀ i : Fin M, IsSOSTubeCertificate (P₁ i) (P₂ i) Q traj Δ t₀ tf := by rfl

/-- Bounded-degree joint SOS tube verification certificate across `M` uncertain obstacles. -/
@[nolint defsWithUnderscore]
def IsBoundedDegreeJointSOSTubeCertificate (deg : ℕ) {M n : ℕ}
    (P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) : Prop :=
  ∀ i : Fin M, IsBoundedDegreeSOSTubeCertificate deg (P₁ i) (P₂ i) Q traj Δ t₀ tf

/-- Definitional characterization of `IsBoundedDegreeJointSOSTubeCertificate`. -/
theorem isBoundedDegreeJointSOSTubeCertificate_def (deg : ℕ) {M n : ℕ}
    (P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsBoundedDegreeJointSOSTubeCertificate deg P₁ P₂ Q traj Δ t₀ tf =
      (∀ i : Fin M, IsBoundedDegreeSOSTubeCertificate deg (P₁ i) (P₂ i) Q traj Δ t₀ tf) := by rfl

/-- Equivalence characterization of `IsBoundedDegreeJointSOSTubeCertificate`. -/
@[simp, grind =] lemma isBoundedDegreeJointSOSTubeCertificate_iff (deg : ℕ) {M n : ℕ}
    (P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ) :
    IsBoundedDegreeJointSOSTubeCertificate deg P₁ P₂ Q traj Δ t₀ tf ↔
      ∀ i : Fin M, IsBoundedDegreeSOSTubeCertificate deg (P₁ i) (P₂ i) Q traj Δ t₀ tf := by rfl

/-- Every bounded-degree joint SOS tube certificate induces an `IsJointSOSTubeCertificate`. -/
theorem IsBoundedDegreeJointSOSTubeCertificate.isJointSOSTubeCertificate {deg M n : ℕ}
    {P₁ P₂ : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {traj : PolyTrajectory n} {Δ t₀ tf : ℝ}
    (h : IsBoundedDegreeJointSOSTubeCertificate deg P₁ P₂ Q traj Δ t₀ tf) :
    IsJointSOSTubeCertificate P₁ P₂ Q traj Δ t₀ tf := fun i ↦ (h i).isSOSTubeCertificate

section JointObstacleTheorems
variable {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ} (μ : Measure Ω)
  (w : Fin M → Ω → Fin d → ℝ) (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ)

/-- Multi-obstacle SOS tube verification for joint inner risk contours. -/
theorem ellipsoidTube_subset_jointInnerRiskContour_of_sos
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
      (fun i ↦ firstMomentPoly μ (w i) (p i)) Q traj Δ t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ (w i) (p i)) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointInnerRiskContour μ w p Δ t := by
  intro t ht x hx; rw [mem_jointInnerRiskContour_iff]
  exact fun i ↦ ellipsoidTube_subset_innerRiskContour_of_sos μ (w i) (p i) Q traj Δ t₀ tf
    (hmom i) (hsos i) (hpos i) t ht hx

/-- Multi-obstacle SOS tube verification for joint exact risk contours. -/
theorem ellipsoidTube_subset_jointRiskContour_of_sos [IsProbabilityMeasure μ]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
      (fun i ↦ firstMomentPoly μ (w i) (p i)) Q traj Δ t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ (w i) (p i)) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointRiskContour μ w p Δ t := by
  intro t ht x hx; rw [mem_jointRiskContour_iff]
  exact fun i ↦ (mem_riskContour_iff μ (w i) (p i) Δ t x).mp
    (ellipsoidTube_subset_riskContour_of_sos μ (w i) (p i) Q traj Δ t₀ tf
      (hmom i) (hsos i) (hpos i) t ht hx)

/-- Strict-mean multi-obstacle SOS tube verification for joint inner risk contours. -/
theorem ellipsoidTube_subset_jointInnerRiskContour_of_sos_strict [IsProbabilityMeasure μ]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
      (fun i ↦ firstMomentPoly μ (w i) (p i)) Q traj Δ t₀ tf)
    (hneg : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly (firstMomentPoly μ (w i) (p i)) x t < 0) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointInnerRiskContour μ w p Δ t := by
  intro t ht x hx; rw [mem_jointInnerRiskContour_iff]
  exact fun i ↦ ellipsoidTube_subset_innerRiskContour_of_sos_strict μ (w i) (p i) Q traj Δ t₀ tf
    (hmom i) (hsos i) (hneg i) t ht hx

/-- Strict-mean multi-obstacle SOS tube verification for joint exact risk contours. -/
theorem ellipsoidTube_subset_jointRiskContour_of_sos_strict [IsProbabilityMeasure μ]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
      (fun i ↦ firstMomentPoly μ (w i) (p i)) Q traj Δ t₀ tf)
    (hneg : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly (firstMomentPoly μ (w i) (p i)) x t < 0) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointRiskContour μ w p Δ t := by
  intro t ht x hx; rw [mem_jointRiskContour_iff]
  exact fun i ↦ (mem_riskContour_iff μ (w i) (p i) Δ t x).mp
    (ellipsoidTube_subset_riskContour_of_sos_strict μ (w i) (p i) Q traj Δ t₀ tf
      (hmom i) (hsos i) (hneg i) t ht hx)

/-- Union-bound collision probability guarantee across `M` obstacles along an SOS-verified
ellipsoidal tube: for all `t ∈ Set.Icc t₀ tf` and `x ∈ ellipsoidTube Q traj t`, the probability of
colliding with at least one obstacle is at most `M * Δ`. -/
theorem jointCollision_measureReal_le_on_ellipsoidTube_of_sos [IsProbabilityMeasure μ]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
      (fun i ↦ firstMomentPoly μ (w i) (p i)) Q traj Δ t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ (w i) (p i)) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      μ.real {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} ≤ (M : ℝ) * Δ :=
  fun t ht _ hx ↦ jointCollision_measureReal_le
    (ellipsoidTube_subset_jointRiskContour_of_sos μ w p Q traj Δ t₀ tf hmom hsos hpos t ht hx)

end JointObstacleTheorems

/-- Risk-allocation union bound along an SOS-verified ellipsoidal tube: when `0 ≤ Δ` and each
obstacle `i : Fin M` admits an SOS certificate at budget `Δ / M`, the joint collision probability
at every point in the tube over `[t₀, tf]` is at most `Δ`. -/
theorem jointCollision_measureReal_le_of_div_on_ellipsoidTube_of_sos
    {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Fin M → Ω → Fin d → ℝ)
    (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) {Δ : ℝ} (hΔ : 0 ≤ Δ) (t₀ tf : ℝ)
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (hsos : IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly μ (w i) (p i))
      (fun i ↦ firstMomentPoly μ (w i) (p i)) Q traj (Δ / M) t₀ tf)
    (hpos : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      0 < evalStateTimePoly (secondMomentPoly μ (w i) (p i)) x t) :
    ∀ t ∈ Set.Icc t₀ tf, ∀ x ∈ ellipsoidTube Q traj t,
      μ.real {ω | ∃ i : Fin M, x ∈ obstacleSet (p i) (w i ω) t} ≤ Δ :=
  fun t ht _ hx ↦ jointCollision_measureReal_le_of_div hΔ fun i ↦
    ellipsoidTube_subset_riskContour_of_sos μ (w i) (p i) Q traj (Δ / M) t₀ tf
      (hmom i) (hsos i) (hpos i) t ht hx

end JointSOSTubeVerification

/-! ### 6. Quadratic Outer Approximation of Risk Contours -/

section OuterQuadApproximation

/-- **Quadratic Outer Approximation SOS Tube Verification (Inner Risk Contour)**: if a lower-degree
(e.g. quadratic) state-time polynomial `q : MvPolynomial (Fin n ⊕ Unit) ℝ` outer-approximates the
complement of `innerRiskContour μ w p Δ t` and `-tubeSubstHom traj q` admits an SOS
representation on `Set.Icc t₀ tf × {x₀ | quadForm Q x₀ ≤ 1}`, then
`ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t` for all `t ∈ Set.Icc t₀ tf`. -/
theorem ellipsoidTube_subset_innerRiskContour_of_outerQuad
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (μ : Measure Ω) (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (q : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ)
    (houter : ∀ t ∈ Set.Icc t₀ tf,
      {x | evalStateTimePoly q x t ≤ 0} ⊆ innerRiskContour μ w p Δ t)
    (σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin n) ℝ)
    (hσ₀ : IsSumSq σ₀) (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂)
    (hcert : -tubeSubstHom traj q = σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ innerRiskContour μ w p Δ t := by
  have hnonneg := evalStateTimePoly_nonneg_on_ellipsoidTube_of_sos
    (-q) Q traj t₀ tf σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ (by simpa [map_neg] using hcert)
  intro t ht x hx
  have hq : evalStateTimePoly q x t ≤ 0 := by
    have hneg := hnonneg t ht x hx; rw [evalStateTimePoly_neg] at hneg; linarith
  exact houter t ht hq

/-- **Quadratic Outer Approximation SOS Tube Verification (Exact Risk Contour)**. -/
theorem ellipsoidTube_subset_riskContour_of_outerQuad
    {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → Fin d → ℝ)
    (p : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) (q : MvPolynomial (Fin n ⊕ Unit) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (traj : PolyTrajectory n) (Δ t₀ tf : ℝ)
    (hmom : ∀ β : Fin d →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w ω j ^ β j) μ)
    (houter : ∀ t ∈ Set.Icc t₀ tf,
      {x | evalStateTimePoly q x t ≤ 0} ⊆ innerRiskContour μ w p Δ t)
    (σ₀ σ₁ σ₂ : MvPolynomial (Unit ⊕ Fin n) ℝ)
    (hσ₀ : IsSumSq σ₀) (hσ₁ : IsSumSq σ₁) (hσ₂ : IsSumSq σ₂)
    (hcert : -tubeSubstHom traj q = σ₀ + σ₁ * timeIntervalPoly t₀ tf + σ₂ * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ riskContour μ w p Δ t :=
  fun t ht ↦ (ellipsoidTube_subset_innerRiskContour_of_outerQuad
    μ w p q Q traj Δ t₀ tf houter σ₀ σ₁ σ₂ hσ₀ hσ₁ hσ₂ hcert t ht).trans
    (innerRiskContour_subset_riskContour_of_moments hmom)

section JointOuterQuad
variable {Ω : Type*} [MeasurableSpace Ω] {M n d : ℕ} (μ : Measure Ω)
  (w : Fin M → Ω → Fin d → ℝ) (p : Fin M → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
  (q : Fin M → MvPolynomial (Fin n ⊕ Unit) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (traj : PolyTrajectory n) (Δ t₀ tf : ℝ)

/-- Multi-obstacle quadratic outer-approximation SOS tube verification for joint inner risk
contours. -/
theorem ellipsoidTube_subset_jointInnerRiskContour_of_outerQuad
    (houter : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf,
      {x | evalStateTimePoly (q i) x t ≤ 0} ⊆ innerRiskContour μ (w i) (p i) Δ t)
    (σ₀ σ₁ σ₂ : Fin M → MvPolynomial (Unit ⊕ Fin n) ℝ)
    (hσ₀ : ∀ i : Fin M, IsSumSq (σ₀ i)) (hσ₁ : ∀ i : Fin M, IsSumSq (σ₁ i))
    (hσ₂ : ∀ i : Fin M, IsSumSq (σ₂ i))
    (hcert : ∀ i : Fin M, -tubeSubstHom traj (q i) =
      σ₀ i + σ₁ i * timeIntervalPoly t₀ tf + σ₂ i * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointInnerRiskContour μ w p Δ t := by
  intro t ht x hx; rw [mem_jointInnerRiskContour_iff]
  exact fun i ↦ ellipsoidTube_subset_innerRiskContour_of_outerQuad μ (w i) (p i) (q i) Q traj
    Δ t₀ tf (houter i) (σ₀ i) (σ₁ i) (σ₂ i) (hσ₀ i) (hσ₁ i) (hσ₂ i) (hcert i) t ht hx

/-- Multi-obstacle quadratic outer-approximation SOS tube verification for joint exact risk
contours. -/
theorem ellipsoidTube_subset_jointRiskContour_of_outerQuad [IsProbabilityMeasure μ]
    (hmom : ∀ (i : Fin M) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p i).totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin d, w i ω j ^ β j) μ)
    (houter : ∀ (i : Fin M), ∀ t ∈ Set.Icc t₀ tf,
      {x | evalStateTimePoly (q i) x t ≤ 0} ⊆ innerRiskContour μ (w i) (p i) Δ t)
    (σ₀ σ₁ σ₂ : Fin M → MvPolynomial (Unit ⊕ Fin n) ℝ)
    (hσ₀ : ∀ i : Fin M, IsSumSq (σ₀ i)) (hσ₁ : ∀ i : Fin M, IsSumSq (σ₁ i))
    (hσ₂ : ∀ i : Fin M, IsSumSq (σ₂ i))
    (hcert : ∀ i : Fin M, -tubeSubstHom traj (q i) =
      σ₀ i + σ₁ i * timeIntervalPoly t₀ tf + σ₂ i * ellipsoidGenPoly Q) :
    ∀ t ∈ Set.Icc t₀ tf, ellipsoidTube Q traj t ⊆ jointRiskContour μ w p Δ t := by
  intro t ht x hx; rw [mem_jointRiskContour_iff]
  exact fun i ↦ (mem_riskContour_iff μ (w i) (p i) Δ t x).mp
    (ellipsoidTube_subset_riskContour_of_outerQuad μ (w i) (p i) (q i) Q traj Δ t₀ tf
      (hmom i) (houter i) (σ₀ i) (σ₁ i) (σ₂ i) (hσ₀ i) (hσ₁ i) (hσ₂ i) (hcert i) t ht hx)

end JointOuterQuad

end OuterQuadApproximation

/-! ### 7. Non-Vacuity Witnesses and Source-Erratum Counterexample -/

section WitnessesAndErrata

@[simp] private lemma evalObstaclePoly_one {n d : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin d → ℝ) (t : ℝ) :
    evalObstaclePoly (1 : MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ) x w t = 1 := by
  simp [evalObstaclePoly_def]

@[simp] private lemma evalStateTimePoly_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    evalStateTimePoly (1 : MvPolynomial (Fin n ⊕ Unit) ℝ) x t = 1 := by
  simp [evalStateTimePoly_def]

@[simp] private lemma eval_timeIntervalPoly_unit (v : Unit ⊕ Fin 2 → ℝ) :
    MvPolynomial.eval v (timeIntervalPoly (n := 2) 0 1) =
      v (Sum.inl ()) * (1 - v (Sum.inl ())) := by simp [timeIntervalPoly_def]

private lemma ellipsoidGenPoly_four_smul_one :
    ellipsoidGenPoly ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      1 - 4 * (MvPolynomial.X (Sum.inr 0) ^ 2 + MvPolynomial.X (Sum.inr 1) ^ 2) := by
  apply MvPolynomial.funext; intro v; rw [ellipsoidGenPoly_def]; simp [Fin.sum_univ_two]; ring

@[simp] private lemma eval_ellipsoidGenPoly_four (v : Unit ⊕ Fin 2 → ℝ) :
    MvPolynomial.eval v (ellipsoidGenPoly ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      1 - 4 * (v (Sum.inr 0) ^ 2 + v (Sum.inr 1) ^ 2) := by
  rw [ellipsoidGenPoly_four_smul_one]; simp

private lemma isSumSq_C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  rw [← Real.sq_sqrt hc, map_pow]; exact (IsSquare.sq _).isSumSq

private lemma isBoundedDegreeSOS_C_mul_sq {σ : Type*} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ d) :
    Optimization.SumOfSquares.IsBoundedDegreeSOS d (MvPolynomial.C c * f ^ 2) := by
  rw [← Real.sq_sqrt hc, map_pow, ← mul_pow]
  exact Optimization.SumOfSquares.isBoundedDegreeSOS_sq
    ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf))

private lemma totalDegree_X_le_one {σ : Type*} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 := (MvPolynomial.totalDegree_X v).le

private lemma totalDegree_add_le {σ : Type*} {f g : MvPolynomial σ ℝ} {k : ℕ}
    (hf : f.totalDegree ≤ k) (hg : g.totalDegree ≤ k) : (f + g).totalDegree ≤ k :=
  (MvPolynomial.totalDegree_add f g).trans (max_le hf hg)

private lemma stateTimePoly_ext {n : ℕ} {P Q : MvPolynomial (Fin n ⊕ Unit) ℝ}
    (h : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      evalStateTimePoly P x t = evalStateTimePoly Q x t) : P = Q := by
  apply MvPolynomial.funext; intro v
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ v (Sum.inl i)
  have hv : v = Sum.elim x (fun _ : Unit ↦ v (Sum.inr ())) := by ext (i | u) <;> rfl
  rw [hv, ← evalStateTimePoly_def, ← evalStateTimePoly_def, h x (v (Sum.inr ()))]

private noncomputable def discRadNoise : ℝ → Fin 1 → ℝ := fun ω _ ↦ (7 + ω) / 20

private noncomputable def discRadObstacle : MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
  MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
    MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2

private noncomputable def discT : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inl ())
private noncomputable def discY0 : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 0)
private noncomputable def discY1 : MvPolynomial (Unit ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)

private noncomputable def discSBase : MvPolynomial (Unit ⊕ Fin 2) ℝ :=
  discT ^ 2 + (discY0 + MvPolynomial.C ((1 : ℝ) / 2)) ^ 2 + discY1 ^ 2

private noncomputable def discS : MvPolynomial (Unit ⊕ Fin 2) ℝ :=
  discSBase + timeIntervalPoly (n := 2) 0 1 +
    MvPolynomial.C ((1 : ℝ) / 4) * ellipsoidGenPoly ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

private lemma rademacher_disc_moments :
    (∀ β : Fin 1 →₀ ℕ, β.degree ≤ 2 * discRadObstacle.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, discRadNoise ω j ^ β j)
        TauCeti.Probability.rademacherMeasure) ∧
    firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle =
      MvPolynomial.C ((1 : ℝ) / 8) -
        (MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2) ∧
    secondMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle =
      MvPolynomial.C ((337 : ℝ) / 20000) -
        MvPolynomial.C ((1 : ℝ) / 4) *
          (MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2) +
        (MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2) ^ 2 := by
  have hmom : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ 2 * discRadObstacle.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, discRadNoise ω j ^ β j)
        TauCeti.Probability.rademacherMeasure := by
    intro β _
    have hprod : (fun ω ↦ ∏ j : Fin 1, discRadNoise ω j ^ β j) =
        fun ω ↦ ((7 + ω) / 20) ^ β 0 := by ext ω; simp [discRadNoise]
    rw [hprod]; exact TauCeti.Probability.integrable_rademacherMeasure _
  have hmom1 : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ discRadObstacle.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, discRadNoise ω j ^ β j)
        TauCeti.Probability.rademacherMeasure :=
    fun β hβ ↦ hmom β (hβ.trans (Nat.le_mul_of_pos_left discRadObstacle.totalDegree two_pos))
  refine ⟨hmom, stateTimePoly_ext fun x t ↦ ?_, stateTimePoly_ext fun x t ↦ ?_⟩
  · rw [evalStateTimePoly_firstMomentPoly _ _ _ x t hmom1]
    have hval : ∀ ω : ℝ, negObstacleRV discRadObstacle discRadNoise x t ω =
        ((7 + ω) / 20) ^ 2 - (x 0 ^ 2 + x 1 ^ 2) := fun ω ↦ by
      simp [discRadObstacle, discRadNoise]
    simp_rw [hval]; rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
      evalStateTimePoly_pow, evalStateTimePoly_X_state]; ring
  · rw [evalStateTimePoly_secondMomentPoly _ _ _ x t hmom]
    have hval : ∀ ω : ℝ, negObstacleRV discRadObstacle discRadNoise x t ω ^ 2 =
        (((7 + ω) / 20) ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 := fun ω ↦ by
      simp [discRadObstacle, discRadNoise]
    simp_rw [hval]; rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [evalStateTimePoly_add, evalStateTimePoly_sub, evalStateTimePoly_C,
      evalStateTimePoly_mul, evalStateTimePoly_pow, evalStateTimePoly_X_state]; ring

private lemma moving_disc_tube_radius_sq_ge :
    let traj : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    tubeSubstHom traj (MvPolynomial.X (Sum.inl 0)) ^ 2 +
        tubeSubstHom traj (MvPolynomial.X (Sum.inl 1)) ^ 2 =
      MvPolynomial.C ((9 : ℝ) / 4) + MvPolynomial.C (3 : ℝ) * discSBase + discS ^ 2 + discY1 ^ 2 +
        MvPolynomial.C (3 : ℝ) * timeIntervalPoly (n := 2) 0 1 +
        MvPolynomial.C ((3 : ℝ) / 4) * ellipsoidGenPoly Q ∧
    discS = discT + discY0 + MvPolynomial.C ((1 : ℝ) / 2) := by
  intro traj Q
  have hsub0 : tubeSubstHom traj (MvPolynomial.X (Sum.inl 0)) = discT + discY0 + 2 := by
    apply MvPolynomial.funext; intro v; simp [traj, polyToTubeVar_def, discT, discY0]; ring
  have hsub1 : tubeSubstHom traj (MvPolynomial.X (Sum.inl 1)) = discY1 := by
    simp [traj, polyToTubeVar_def, discY1]
  have hs_eq : discS = discT + discY0 + MvPolynomial.C ((1 : ℝ) / 2) := by
    apply MvPolynomial.funext; intro v; simp [discS, discSBase, discT, discY0, discY1]; ring
  refine ⟨?_, hs_eq⟩
  apply MvPolynomial.funext; intro v
  rw [hsub0, hsub1, hs_eq]; simp [discSBase, Q, discT, discY0, discY1]; ring

/-- **Non-Vacuity Witness (Moving 2D Ellipsoidal Tube against Non-Gaussian Disc Obstacle)**:
for the 2D circular uncertain obstacle `p(x, y, w, t) = x ^ 2 + y ^ 2 - w ^ 2` with Rademacher
noise `w(ω) ∈ {3 / 10, 4 / 10}`, moving nominal trajectory `traj(t) = (2 + t, 0)` over `[0, 1]`,
positive-definite shape matrix `Q = 4 • 1` (radius `1 / 2`), and risk bound `Δ = 1 / 10`, the
moment polynomials `(secondMomentPoly μ w p, firstMomentPoly μ w p)` admit an explicit degree-2
`IsBoundedDegreeSOSTubeCertificate` (and `IsSOSTubeCertificate`), certifying
`ellipsoidTube Q traj t ⊆ innerRiskContour μ w p (1 / 10) t` and
`ellipsoidTube Q traj t ⊆ riskContour μ w p (1 / 10) t` for all `t ∈ Set.Icc 0 1`. -/
theorem nonvacuous_sosTubeCertificate_moving_disc :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun ω _ ↦ (7 + ω) / 20
    let p : ObstaclePoly 2 1 :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
    let traj : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Q.PosDef ∧
    IsBoundedDegreeSOSTubeCertificate 2
      (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj (1 / 10) 0 1 ∧
    IsSOSTubeCertificate
      (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj (1 / 10) 0 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ellipsoidTube Q traj t ⊆ innerRiskContour μ w p (1 / 10) t ∧
      ellipsoidTube Q traj t ⊆ riskContour μ w p (1 / 10) t) := by
  intro μ w p traj Q
  change Q.PosDef ∧
    IsBoundedDegreeSOSTubeCertificate 2
      (secondMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
      (firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
      Q traj (1 / 10) 0 1 ∧
    IsSOSTubeCertificate
      (secondMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
      (firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
      Q traj (1 / 10) 0 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ellipsoidTube Q traj t ⊆
        innerRiskContour TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle
          (1 / 10) t ∧
      ellipsoidTube Q traj t ⊆
        riskContour TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle (1 / 10) t)
  obtain ⟨hmom, hP2_eq, hP1_eq⟩ := rademacher_disc_moments
  obtain ⟨hr2_eq, hs_eq⟩ := moving_disc_tube_radius_sq_ge
  have hQ_posDef : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  let w0 : TubeSOSPoly 2 := MvPolynomial.C 3 * discS + discS ^ 2 + discY1 ^ 2
  let σ₃ : TubeSOSPoly 2 :=
    MvPolynomial.C ((17 : ℝ) / 8) + MvPolynomial.C 3 * discSBase + discS ^ 2 + discY1 ^ 2
  let σ₀ : TubeSOSPoly 2 :=
    MvPolynomial.C ((22523 : ℝ) / 50000) +
      MvPolynomial.C ((17 : ℝ) / 40) * (MvPolynomial.C 3 * discSBase + discY1 ^ 2) +
      MvPolynomial.C ((17 : ℝ) / 40) * discS ^ 2 + MvPolynomial.C ((1 : ℝ) / 10) * w0 ^ 2
  have heq₂ : -tubeSubstHom traj
      (firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle) =
      σ₃ + MvPolynomial.C 3 * timeIntervalPoly (n := 2) 0 1 +
        MvPolynomial.C ((3 : ℝ) / 4) * ellipsoidGenPoly Q := by
    rw [hP2_eq, map_sub, tubeSubstHom_C, map_add, map_pow, map_pow, neg_sub, hr2_eq]
    apply MvPolynomial.funext; intro v
    simp [σ₃, discS, discSBase, discT, discY0, discY1, Q]; ring
  have heq₁ : tubeSubstHom traj
      (firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle) ^ 2 -
      MvPolynomial.C (1 - (1 : ℝ) / 10) * tubeSubstHom traj
        (secondMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle) =
      σ₀ + MvPolynomial.C ((51 : ℝ) / 40) * timeIntervalPoly (n := 2) 0 1 +
        MvPolynomial.C ((51 : ℝ) / 160) * ellipsoidGenPoly Q := by
    rw [hP2_eq, hP1_eq]; simp only [map_sub, map_add, map_mul, map_pow, tubeSubstHom_C]; rw [hr2_eq]
    apply MvPolynomial.funext; intro v
    simp [σ₀, w0, discS, discSBase, discT, discY0, discY1, Q]; ring
  have hdeg_T : discT.totalDegree ≤ 1 := totalDegree_X_le_one _
  have hdeg_Y0 : discY0.totalDegree ≤ 1 := totalDegree_X_le_one _
  have hdeg_Y1 : discY1.totalDegree ≤ 1 := totalDegree_X_le_one _
  have hdeg_s : discS.totalDegree ≤ 2 := by
    rw [hs_eq]; exact totalDegree_add_le
      (totalDegree_add_le (hdeg_T.trans (by omega)) (hdeg_Y0.trans (by omega))) (by simp)
  have hdeg_w0 : w0.totalDegree ≤ 2 := by
    have hw0_eq : w0 = (discT + discY0 + 2) ^ 2 + discY1 ^ 2 - MvPolynomial.C ((9 : ℝ) / 4) := by
      apply MvPolynomial.funext; intro v
      dsimp [w0]; rw [hs_eq]; simp [discT, discY0, discY1]; ring
    rw [hw0_eq]
    have h2 : (2 : TubeSOSPoly 2).totalDegree ≤ 1 := by
      rw [← map_ofNat MvPolynomial.C 2, MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    have hd : (discT + discY0 + 2).totalDegree ≤ 1 :=
      totalDegree_add_le (totalDegree_add_le hdeg_T hdeg_Y0) h2
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_add_le
      ((MvPolynomial.totalDegree_pow _ 2).trans (by omega))
      ((MvPolynomial.totalDegree_pow discY1 2).trans (Nat.mul_le_mul_left 2 hdeg_Y1))) (by simp))
  have hb_sBase : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 discSBase :=
    ((Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdeg_T.trans (by omega))).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq
        (totalDegree_add_le (hdeg_Y0.trans (by omega)) (by simp)))).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdeg_Y1.trans (by omega)))
  have hb₀ : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 σ₀ := by
    refine (((Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num)).add ?_).add
      (isBoundedDegreeSOS_C_mul_sq (by norm_num) hdeg_s)).add
      (isBoundedDegreeSOS_C_mul_sq (by norm_num) hdeg_w0)
    rw [← MvPolynomial.smul_eq_C_mul]
    refine Optimization.SumOfSquares.IsBoundedDegreeSOS.smul (by norm_num) ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact (hb_sBase.smul (by norm_num)).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdeg_Y1.trans (by omega)))
  have hb₃ : Optimization.SumOfSquares.IsBoundedDegreeSOS 2 σ₃ := by
    refine (((Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num)).add ?_).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq hdeg_s)).add
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (hdeg_Y1.trans (by omega)))
    rw [← MvPolynomial.smul_eq_C_mul]; exact hb_sBase.smul (by norm_num)
  have hbd : IsBoundedDegreeSOSTubeCertificate 2
      (secondMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
      (firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
      Q traj (1 / 10) 0 1 :=
    ⟨σ₀, MvPolynomial.C ((51 : ℝ) / 40), MvPolynomial.C ((51 : ℝ) / 160),
      σ₃, MvPolynomial.C 3, MvPolynomial.C ((3 : ℝ) / 4), hb₀,
      Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num),
      Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num), hb₃,
      Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num),
      Optimization.SumOfSquares.isBoundedDegreeSOS_C 2 (by norm_num), heq₁, heq₂⟩
  have hsos := hbd.isSOSTubeCertificate
  have hneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ ellipsoidTube Q traj t,
      evalStateTimePoly
        (firstMomentPoly TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle)
        x t < 0 := by
    intro t ht x hx; rw [mem_ellipsoidTube_smul_one_iff] at hx
    have hcoord : (x 0 - (t + 2)) ^ 2 ≤ (1 / 2) ^ 2 := by
      have hsq : (x 0 - evalPolyTraj traj t 0) ^ 2 ≤ ‖x - evalPolyTraj traj t‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (x - evalPolyTraj traj t),
          Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x 1 - evalPolyTraj traj t 1)]
      have htraj0 : evalPolyTraj traj t 0 = t + 2 := by simp [traj]
      rw [htraj0] at hsq; linarith
    have hx0_ge : (3 : ℝ) / 2 ≤ x 0 :=
      by linarith [(abs_le_of_sq_le_sq' hcoord (by norm_num)).1, ht.1]
    rw [hP2_eq]; simp only [evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
      evalStateTimePoly_pow, evalStateTimePoly_X_state]; nlinarith [sq_nonneg (x 1)]
  exact ⟨hQ_posDef, hbd, hsos, fun t ht ↦
    ⟨ellipsoidTube_subset_innerRiskContour_of_sos_strict _ _ _ Q traj (1 / 10) 0 1 hmom hsos hneg
      t ht,
     ellipsoidTube_subset_riskContour_of_sos_strict _ _ _ Q traj (1 / 10) 0 1 hmom hsos hneg
      t ht⟩⟩

/-- **Non-Vacuity Witness (Quadratic Outer Approximation of Risk Contour)**: using the quadratic
state-time polynomial `q(x, t) = 1 / 4 - (x₀ ^ 2 + x₁ ^ 2)`, whose sublevel set
`{x | evalStateTimePoly q x t ≤ 0}` outer-approximates the complement of
`innerRiskContour μ w p (1 / 10) t` for the Rademacher disc obstacle `p(x, y, w, t) =
x ^ 2 + y ^ 2 - w ^ 2` (`w ∈ {3 / 10, 4 / 10}`),
`ellipsoidTube_subset_innerRiskContour_of_outerQuad` certifies
`ellipsoidTube Q traj t ⊆ innerRiskContour μ w p (1 / 10) t` along the moving tube. -/
theorem nonvacuous_outerQuad_moving_disc :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun ω _ ↦ (7 + ω) / 20
    let p : ObstaclePoly 2 1 :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
        MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
    let traj : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ellipsoidTube Q traj t ⊆ innerRiskContour μ w p (1 / 10) t := by
  intro μ w p traj Q
  change ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ellipsoidTube Q traj t ⊆
      innerRiskContour TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle (1 / 10) t
  let q : StateTimePoly 2 :=
    MvPolynomial.C ((1 : ℝ) / 4) -
      (MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2)
  obtain ⟨hmom, hP2_eq, hP1_eq⟩ := rademacher_disc_moments
  obtain ⟨hr2_eq, _⟩ := moving_disc_tube_radius_sq_ge
  have houter : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      {x | evalStateTimePoly q x t ≤ 0} ⊆
        innerRiskContour TauCeti.Probability.rademacherMeasure discRadNoise discRadObstacle
          (1 / 10) t := by
    intro t _ x hx
    change evalStateTimePoly q x t ≤ 0 at hx
    simp only [q, evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
      evalStateTimePoly_pow, evalStateTimePoly_X_state] at hx
    have hr2 : (1 : ℝ) / 4 ≤ x 0 ^ 2 + x 1 ^ 2 := by linarith
    refine mem_innerRiskContour_of_momentPoly_neg _ _ _ (1 / 10) t x hmom ?_ ?_
    · rw [hP2_eq]; simp only [evalStateTimePoly_sub, evalStateTimePoly_C, evalStateTimePoly_add,
        evalStateTimePoly_pow, evalStateTimePoly_X_state]; linarith
    · rw [hP1_eq, hP2_eq]; simp only [evalStateTimePoly_add, evalStateTimePoly_sub,
        evalStateTimePoly_C, evalStateTimePoly_mul, evalStateTimePoly_pow,
        evalStateTimePoly_X_state]
      set r2 : ℝ := x 0 ^ 2 + x 1 ^ 2; nlinarith [sq_nonneg (r2 - 1 / 4)]
  let σ₀ : TubeSOSPoly 2 :=
    MvPolynomial.C 2 + MvPolynomial.C 3 * discSBase + discS ^ 2 + discY1 ^ 2
  have hσ₀ : IsSumSq σ₀ :=
    (((isSumSq_C (by norm_num)).add ((isSumSq_C (by norm_num)).mul
      (((IsSquare.sq discT).isSumSq.add (IsSquare.sq _).isSumSq).add
        (IsSquare.sq discY1).isSumSq))).add
      (IsSquare.sq discS).isSumSq).add (IsSquare.sq discY1).isSumSq
  have hcert : -tubeSubstHom traj q =
      σ₀ + MvPolynomial.C 3 * timeIntervalPoly (n := 2) 0 1 +
        MvPolynomial.C ((3 : ℝ) / 4) * ellipsoidGenPoly Q := by
    dsimp [q]; rw [map_sub, tubeSubstHom_C, map_add, map_pow, map_pow, neg_sub, hr2_eq]
    apply MvPolynomial.funext; intro v; simp [σ₀, discS, discSBase, discT, discY0, discY1, Q]; ring
  exact ellipsoidTube_subset_innerRiskContour_of_outerQuad
    _ _ _ q Q traj (1 / 10) 0 1 houter σ₀ (MvPolynomial.C 3) (MvPolynomial.C ((3 : ℝ) / 4))
    hσ₀ (isSumSq_C (by norm_num)) (isSumSq_C (by norm_num)) hcert

/-- **Source Erratum Counterexample (Unnegated Second Moment Equation in `SOS_t_Cond1`)**:
for the unit-disc obstacle `p(x, y, w, t) = x ^ 2 + y ^ 2 - 1` on `ℝ ^ 2`, stationary trajectory
`traj(t) = (0, 0)`, positive-definite shape matrix `Q = 4 • 1` (radius `1 / 2` inside the unit
disc), time interval `[0, 1]`, and risk level `Δ = 1 / 10`, the unnegated SOS equations
`tubeSubstHom traj P₂ ^ 2 - C (1 - Δ) * tubeSubstHom traj P₁ =
  σ₀ + σ₁ * t(1 - t) + σ₂ * (1 - x₀ᵀ Q x₀)`
and `+tubeSubstHom traj P₂ = σ₃ + σ₄ * t(1 - t) + σ₅ * (1 - x₀ᵀ Q x₀)` hold with explicit SOS
multipliers, whereas every point of `ellipsoidTube Q traj t` collides with probability `1 > 1 / 10`,
so `¬ (ellipsoidTube Q traj t ⊆ riskContour μ w p (1 / 10) t)`. -/
theorem erratum_unsigned_sos_tube_counterexample :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let p : MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 - 1
    let traj : PolyTrajectory 2 := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let P₁ := secondMomentPoly μ w p
    let P₂ := firstMomentPoly μ w p
    (∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin 2) ℝ,
      IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧ IsSumSq σ₄ ∧ IsSumSq σ₅ ∧
      tubeSubstHom traj P₂ ^ 2 - MvPolynomial.C (1 - (1 : ℝ) / 10) * tubeSubstHom traj P₁ =
        σ₀ + σ₁ * timeIntervalPoly (n := 2) 0 1 + σ₂ * ellipsoidGenPoly Q ∧
      tubeSubstHom traj P₂ =
        σ₃ + σ₄ * timeIntervalPoly (n := 2) 0 1 + σ₅ * ellipsoidGenPoly Q) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ (ellipsoidTube Q traj t ⊆ riskContour μ w p (1 / 10) t)) := by
  intro μ w p traj Q P₁ P₂
  have hmom : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ 2 * p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, w ω j ^ β j) μ := fun _ _ ↦ by simp [w]
  have hmom1 : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ p.totalDegree →
      Integrable (fun ω ↦ ∏ j : Fin 1, w ω j ^ β j) μ :=
    fun β hβ ↦ hmom β (hβ.trans (Nat.le_mul_of_pos_left p.totalDegree two_pos))
  have hP2_eq : P₂ = 1 - (MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2) := by
    refine stateTimePoly_ext fun x t ↦ ?_
    change evalStateTimePoly (firstMomentPoly μ w p) x t = _
    rw [evalStateTimePoly_firstMomentPoly μ w p x t hmom1]
    have hval : ∀ ω : ℝ, negObstacleRV p w x t ω = 1 - (x 0 ^ 2 + x 1 ^ 2) := fun ω ↦ by
      simp [p]
    simp_rw [hval, integral_const, probReal_univ, one_smul]; simp
  have hP1_eq : P₁ =
      (1 - (MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2)) ^ 2 := by
    refine stateTimePoly_ext fun x t ↦ ?_
    change evalStateTimePoly (secondMomentPoly μ w p) x t = _
    rw [evalStateTimePoly_secondMomentPoly μ w p x t hmom]
    have hval : ∀ ω : ℝ, negObstacleRV p w x t ω ^ 2 = (1 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 :=
      fun ω ↦ by simp [p]
    simp_rw [hval, integral_const, probReal_univ, one_smul]; simp
  have hsub0 : tubeSubstHom traj (MvPolynomial.X (Sum.inl 0)) = discY0 := by
    simp [traj, polyToTubeVar_def, discY0]
  have hsub1 : tubeSubstHom traj (MvPolynomial.X (Sum.inl 1)) = discY1 := by
    simp [traj, polyToTubeVar_def, discY1]
  refine ⟨⟨MvPolynomial.C ((1 : ℝ) / 10) * (1 - (discY0 ^ 2 + discY1 ^ 2)) ^ 2, 0, 0,
      MvPolynomial.C ((3 : ℝ) / 4), 0, MvPolynomial.C ((1 : ℝ) / 4),
      (isSumSq_C (by norm_num)).mul (IsSquare.sq _).isSumSq, IsSumSq.zero, IsSumSq.zero,
      isSumSq_C (by norm_num), IsSumSq.zero, isSumSq_C (by norm_num), ?_, ?_⟩, ?_⟩
  · rw [hP2_eq, hP1_eq]; simp only [map_sub, map_one, map_add, map_pow, hsub0, hsub1]
    apply MvPolynomial.funext; intro v; simp [discY0, discY1]; ring
  · rw [hP2_eq]; simp only [map_sub, map_one, map_add, map_pow, hsub0, hsub1]
    apply MvPolynomial.funext; intro v; simp [Q, discY0, discY1]; ring
  · intro t _ hsub
    have hrc := (mem_riskContour_iff μ w p (1 / 10) t 0).mp
      (hsub (by simp [traj] : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ellipsoidTube Q traj t))
    have huniv : {ω : ℝ | (0 : EuclideanSpace ℝ (Fin 2)) ∈ obstacleSet p (w ω) t} = Set.univ := by
      ext ω; simp [p]
    rw [huniv, probReal_univ] at hrc; norm_num at hrc

end WitnessesAndErrata

end Papers.arxiv_2303_01631
