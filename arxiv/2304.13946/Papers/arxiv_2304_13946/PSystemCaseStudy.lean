module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Niklas Kolbe, Siegfried
   Müller, "A central scheme for coupled hyperbolic systems", arXiv:2304.13946,
   https://arxiv.org/abs/2304.13946v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2304_13946.LinearCoupling

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Case Study: The Coupled $p$-System and Gas-Turbine Interface Conditions

Formalizes Section 5 of Herty, Kolbe, and Müller (`arXiv:2304.13946v1`):

- **The $p$-system and original gas-turbine coupling (`\eqref{eq:psystem}`–
  `\eqref{eq:psystemcontinuousdensity}`)**: $\gamma$-law pressure $p(\rho) = \alpha \rho^\gamma$,
  differentiability $p'(\rho) = \alpha \gamma \rho^{\gamma - 1}$, conservative flux
  $F(\rho, m) = (m, m^2/\rho + p(\rho))$, original turbine jump condition
  $\rho_R v_R = \rho_L v_L + \mathcal{E}$ and $p(\rho_R) = p(\rho_L)$, and equivalence of
  pressure continuity with density continuity $\rho_R = \rho_L$ for $\alpha, \gamma > 0$ on
  nonnegative densities.
- **Relaxation system, flux Jacobian, subcharacteristic condition, and linear coupling approaches
  1–3 (`\eqref{eq:psystemrelaxation}`–`\eqref{eq:psystemrelaxationcoupling}`)**:
  exact flux Jacobian $DF(U)$, characteristic eigenvalues $v \mp c$ and eigenvectors, relaxation
  matrix $A = a I_2$, characteristic speed bound $|v \pm c| \le \sqrt{a}$, Löwner
  subcharacteristic condition $A - DF(U)^2 \ge 0$ at rest, and proofs that linear coupling
  approaches 1 ($\beta_1 = 1, \beta_2 = 0$), 2 ($\beta_1 = 0, \beta_2 = 1$), and
  3 ($\beta_1 = 1, \beta_2 = 1$) all fail consistency (including on positive densities)
  whenever $\mathcal{E} \neq 0$.
- **Nonlinear coupling approach 4 (`\eqref{eq:nonlinearV2condition}`) and consistency**:
  derivation of the nonlinear $V_2$ jump
  $g^V(U_L) = \mathcal{E} (0, (2 \rho_L v_L + \mathcal{E}) / \rho_L)^T$ and proof that
  Approach 4 is consistent with the original $p$-system coupling on positive densities.
- **Explicit Riemann solvers, uniqueness, and zero-relaxation regularity for Approaches 1–4
  (`\eqref{eq:psystemrelaxationcouplingsigma}`–`\eqref{eq:solve4Vcomponents}`)**:
  closed-form coupling states $(Q_R, Q_L)$, uniqueness, $C^1$ smoothness, and
  $\mathcal{O}(\varepsilon)$ asymptotic preservation for both linear Approaches 1–3
  (`\eqref{eq:psystemrelaxationcouplingsigma}`–`\eqref{eq:psystemrelaxationcouplingdata}`) and
  nonlinear Approach 4 (`\eqref{eq:solve4parametrization}`–`\eqref{eq:solve4Vcomponents}`).
- **Numerical test-case quantities (`\eqref{eq:couplingerrors}`) and non-vacuity witness**:
  time-dependent momentum outtake $\mathcal{E}(t) \le 0$, CFL time increment, interface coupling
  errors $E^1, E^2$, and a joint positive-density non-vacuity witness.

## Main declarations

- **Section 5 (`pSystemPressure`–`pSystemOriginalCoupling_eq_zero_iff`)**:
  `pSystemPressure`, `pSystemPressureDeriv`, `hasDerivAt_pSystemPressure`, `pSystemFlux`,
  `pSystemOriginalCoupling`, `pSystemOriginalCoupling_eq_zero_iff`.
- **Section 5.1 Jacobian & subcharacteristic (`pSystemFluxJacobian`)**:
  `pSystemSpeed`, `pSystemFluxJacobian`, `fluxJacobianMatrix_pSystemFlux`,
  `pSystemFluxJacobian_mulVec_eigenvec`, `pSystemFluxJacobian_charpoly_eval`,
  `pSystem_characteristic_speed_bound`, `pSystem_isSubcharacteristic_at_rest`.
- **Section 5.1 Linear vs. nonlinear coupling (`pSystemLinearCoupling`–Approach 4)**:
  `pSystemLinearCoupling`, `pSystemParamVec`, `pSystemLinearCoupling_eq_affineLinearCoupling`,
  `pSystem_approach1_inconsistent`, `pSystem_approach2_inconsistent`,
  `pSystem_approach3_inconsistent`, `pSystem_approaches123_inconsistent_on_pos_density`,
  `pSystem_momentumFlux_jump_identity`, `pSystemNonlinearJump`, `pSystemNonlinearCoupling`,
  `pSystemNonlinearCoupling_eq`, `pSystem_approach4_consistent_on_pos_density`.

- **Section 5.2 Riemann solvers & $C^1$ / $\mathcal{O}(\varepsilon)$ regularity**:
  `pSystemLinearSigmaMinus`, `pSystemLinearSigmaPlus`, `pSystemLinearRiemannSolver`,
  `pSystemLinearSystemMatrixInv`, `pSystem_linearSystemMatrix_mul_inv`,
  `pSystemLinearRiemannSolver_isHalfRiemannSolution`, `pSystemLinearRiemannSolver_unique`,
  `contDiff_pSystemLinearRiemannSolver`, `pSystemLinearRiemannSolver_isBigO`,
  `pSystemNonlinearRhoL`, `pSystemNonlinearSigmaPlus`, `pSystemNonlinearSigmaMinus`,
  `pSystemNonlinearRiemannSolver`, `pSystemNonlinearRiemannSolver_isHalfRiemannSolution`,
  `pSystemNonlinearRiemannSolver_unique`, `contDiffAt_pSystemNonlinearRiemannSolver`,
  `contDiffOn_pSystemNonlinearRiemannSolver`, `pSystemNonlinearRiemannSolver_isBigO`.
- **Section 5.3 Numerical experiment quantities & witness**:
  `turbineMomentumOuttake`, `turbineMomentumOuttake_values`, `turbineMomentumOuttake_nonpos`,
  `cflTimeStep`, `couplingErrorMomentum`, `couplingErrorDensity`, `discreteL1CouplingError`,
  `pSystem_nonvacuity_witness`.


## Source correspondence

- `system-coupling.tex`:
  - Section 5: `\eqref{eq:psystem}`–`\eqref{eq:psystemcontinuousdensity}`.
  - Section 5.1:
    `\eqref{eq:psystemrelaxation}`–`\eqref{eq:nonlinearV2condition}`.
  - Section 5.2: `\eqref{eq:psystemrelaxationcouplingsigma}`–`\eqref{eq:solve4Vcomponents}`.
  - Section 5.3: turbine outtake, CFL step, and `\eqref{eq:couplingerrors}`.
- See `Papers/arxiv_2304_13946/README.md` for an overview of all modules in this formalization.
-/

@[expose] public section

namespace Papers.arxiv_2304_13946

open Filter Topology
open scoped Matrix

/-! ### 5. The $p$-System and Gas-Turbine Coupling -/

/-- The $\gamma$-law pressure function $p(\rho) = \alpha \rho^\gamma$. -/
noncomputable def pSystemPressure (alpha gamma rho : ℝ) : ℝ :=
  alpha * rho ^ gamma

/-- Derivative $p'(\rho) = \alpha \gamma \rho^{\gamma - 1}$ of the $\gamma$-law pressure. -/
noncomputable def pSystemPressureDeriv (alpha gamma rho : ℝ) : ℝ :=
  alpha * gamma * rho ^ (gamma - 1)

private theorem hasDerivAt_pSystemPressure_of_ne_zero (alpha gamma : ℝ) {rho : ℝ}
    (hrho : rho ≠ 0) :
    HasDerivAt (pSystemPressure alpha gamma) (pSystemPressureDeriv alpha gamma rho) rho := by
  have h1 : HasDerivAt (fun r : ℝ ↦ alpha * r ^ gamma)
      (alpha * (gamma * rho ^ (gamma - 1))) rho :=
    (Real.hasDerivAt_rpow_const (p := gamma) (Or.inl hrho)).const_mul alpha
  rw [pSystemPressureDeriv, mul_assoc]
  exact h1

/-- For $\rho > 0$, the $\gamma$-law pressure $p(\rho) = \alpha \rho^\gamma$ has derivative
$p'(\rho) = \alpha \gamma \rho^{\gamma - 1}$. -/
theorem hasDerivAt_pSystemPressure (alpha gamma : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    HasDerivAt (pSystemPressure alpha gamma) (pSystemPressureDeriv alpha gamma rho) rho :=
  hasDerivAt_pSystemPressure_of_ne_zero alpha gamma hrho.ne'

/-- Conservative flux $F(\rho, m) = (m, m^2 / \rho + p(\rho))^T$ of the $p$-system, using
conservative variables $U = (\rho, m) = (\rho, \rho v)$. -/
noncomputable def pSystemFlux (alpha gamma : ℝ)
    (U : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![U 1, (U 1) ^ 2 / U 0 + pSystemPressure alpha gamma (U 0)]

@[simp]
lemma pSystemFlux_apply_zero (alpha gamma : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    pSystemFlux alpha gamma U 0 = U 1 := rfl

@[simp]
lemma pSystemFlux_apply_one (alpha gamma : ℝ) (U : EuclideanSpace ℝ (Fin 2)) :
    pSystemFlux alpha gamma U 1 = (U 1) ^ 2 / U 0 + pSystemPressure alpha gamma (U 0) := rfl

/-- Original gas-turbine interface coupling residual
$\Psi_U(U_R, U_L) = (m_R - m_L - \mathcal{E},\; p(\rho_R) - p(\rho_L))^T$
(`\eqref{eq:psystemjumpcondition}`). -/
noncomputable def pSystemOriginalCoupling (alpha gamma E : ℝ)
    (UR UL : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![UR 1 - UL 1 - E,
    pSystemPressure alpha gamma (UR 0) - pSystemPressure alpha gamma (UL 0)]

/-- For $\alpha > 0$, $\gamma > 0$, and nonnegative densities $\rho_R, \rho_L \ge 0$,
the original coupling condition `\eqref{eq:psystemjumpcondition}` is equivalent to
$m_R = m_L + \mathcal{E}$ together with continuous density $\rho_R = \rho_L$
(`\eqref{eq:psystemcontinuousdensity}`). -/
theorem pSystemOriginalCoupling_eq_zero_iff {alpha gamma E : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    {UR UL : EuclideanSpace ℝ (Fin 2)}
    (hUR : 0 ≤ UR 0) (hUL : 0 ≤ UL 0) :
    pSystemOriginalCoupling alpha gamma E UR UL = 0 ↔
      UR 1 = UL 1 + E ∧ UR 0 = UL 0 := by
  constructor
  · intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    simp only [pSystemOriginalCoupling, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply] at h0 h1
    have hp : UR 0 ^ gamma = UL 0 ^ gamma := by unfold pSystemPressure at h1; nlinarith
    exact ⟨by linarith, Real.rpow_left_injOn hgamma.ne' hUR hUL hp⟩
  · rintro ⟨hm, hrho⟩
    ext i
    fin_cases i <;> simp [pSystemOriginalCoupling, pSystemPressure, hm, hrho]


/-! ### 5.1 Relaxation System, Flux Jacobian, and Subcharacteristic Condition -/

/-- Isotropic relaxation speed vector $a \mathbf{1}_2$ corresponding to $A = a I_2$
(`\eqref{eq:psystemrelaxation}`). -/
def pSystemSpeed (a : ℝ) : Fin 2 → ℝ := fun _ ↦ a

/-- Flux Jacobian $DF(\rho, \rho v) = \begin{pmatrix} 0 & 1 \\ -v^2 + p'(\rho) & 2v \end{pmatrix}$
of the $p$-system at density $\rho$ and velocity $v$. -/
noncomputable def pSystemFluxJacobian (alpha gamma rho v : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -v ^ 2 + pSystemPressureDeriv alpha gamma rho
    | 1, 1 => 2 * v

private noncomputable def lpCoordCLM (m : ℕ) (i : Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  { toFun := fun x ↦ x i
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := PiLp.continuous_apply 2 _ i }

@[simp]
private theorem lpCoordCLM_apply (m : ℕ) (i : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    lpCoordCLM m i x = x i := rfl

private noncomputable def toLpCLM (m : ℕ) :
    (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := WithLp.toLp 2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := by fun_prop }

@[simp]
private theorem toLpCLM_apply (m : ℕ) (x : Fin m → ℝ) :
    toLpCLM m x = WithLp.toLp 2 x := rfl

private theorem contDiff_euclidean2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)}
    (h0 : ContDiff ℝ 1 (fun x ↦ f x 0)) (h1 : ContDiff ℝ 1 (fun x ↦ f x 1)) :
    ContDiff ℝ 1 f :=
  (toLpCLM 2).contDiff.comp (contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1])

private theorem contDiffAt_euclidean2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 2)} {x₀ : E}
    (h0 : ContDiffAt ℝ 1 (fun x ↦ f x 0) x₀) (h1 : ContDiffAt ℝ 1 (fun x ↦ f x 1) x₀) :
    ContDiffAt ℝ 1 f x₀ :=
  (toLpCLM 2).contDiff.contDiffAt.comp x₀
    (contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1])


private theorem contDiff_statePair2 {f : StatePair 2 → StatePair 2}
    (h110 : ContDiff ℝ 1 (fun q ↦ (f q).1.1 0)) (h111 : ContDiff ℝ 1 (fun q ↦ (f q).1.1 1))
    (h120 : ContDiff ℝ 1 (fun q ↦ (f q).1.2 0)) (h121 : ContDiff ℝ 1 (fun q ↦ (f q).1.2 1))
    (h210 : ContDiff ℝ 1 (fun q ↦ (f q).2.1 0)) (h211 : ContDiff ℝ 1 (fun q ↦ (f q).2.1 1))
    (h220 : ContDiff ℝ 1 (fun q ↦ (f q).2.2 0)) (h221 : ContDiff ℝ 1 (fun q ↦ (f q).2.2 1)) :
    ContDiff ℝ 1 f :=
  ((contDiff_euclidean2 h110 h111).prodMk (contDiff_euclidean2 h120 h121)).prodMk
    ((contDiff_euclidean2 h210 h211).prodMk (contDiff_euclidean2 h220 h221))

private theorem contDiffAt_statePair2 {f : StatePair 2 → StatePair 2} {q₀ : StatePair 2}
    (h110 : ContDiffAt ℝ 1 (fun q ↦ (f q).1.1 0) q₀)
    (h111 : ContDiffAt ℝ 1 (fun q ↦ (f q).1.1 1) q₀)
    (h120 : ContDiffAt ℝ 1 (fun q ↦ (f q).1.2 0) q₀)
    (h121 : ContDiffAt ℝ 1 (fun q ↦ (f q).1.2 1) q₀)
    (h210 : ContDiffAt ℝ 1 (fun q ↦ (f q).2.1 0) q₀)
    (h211 : ContDiffAt ℝ 1 (fun q ↦ (f q).2.1 1) q₀)
    (h220 : ContDiffAt ℝ 1 (fun q ↦ (f q).2.2 0) q₀)
    (h221 : ContDiffAt ℝ 1 (fun q ↦ (f q).2.2 1) q₀) :
    ContDiffAt ℝ 1 f q₀ :=
  ((contDiffAt_euclidean2 h110 h111).prodMk (contDiffAt_euclidean2 h120 h121)).prodMk
    ((contDiffAt_euclidean2 h210 h211).prodMk (contDiffAt_euclidean2 h220 h221))

/-- For any state $U = (\rho, m)$ with nonzero density $\rho \neq 0$, the Fréchet Jacobian
matrix `fluxJacobianMatrix (pSystemFlux alpha gamma) U` coincides with
`pSystemFluxJacobian alpha gamma (U 0) (U 1 / U 0)`. -/
theorem fluxJacobianMatrix_pSystemFlux (alpha gamma : ℝ)
    {U : EuclideanSpace ℝ (Fin 2)} (hrho : U 0 ≠ 0) :
    fluxJacobianMatrix (pSystemFlux alpha gamma) U =
      pSystemFluxJacobian alpha gamma (U 0) (U 1 / U 0) := by
  let c₀ := lpCoordCLM 2 0
  let c₁ := lpCoordCLM 2 1
  have hc₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) c₀ U := c₀.hasFDerivAt
  have hc₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) c₁ U := c₁.hasFDerivAt
  have hdiv := (hc₁.pow 2).mul ((hasDerivAt_inv hrho).comp_hasFDerivAt U hc₀)
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ pSystemPressure alpha gamma (x 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ (pSystemPressureDeriv alpha gamma (U 0))).comp c₀)
      U :=
    HasFDerivAt.comp (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
      (g := pSystemPressure alpha gamma) U
      (hasDerivAt_pSystemPressure_of_ne_zero alpha gamma hrho).hasFDerivAt hc₀
  let r₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ((U 1 ^ 2 • -(U 0 ^ 2)⁻¹ • c₀) + (U 0)⁻¹ • (2 • U 1 ^ (2 - 1)) • c₁) +
      (ContinuousLinearMap.toSpanSingleton ℝ (pSystemPressureDeriv alpha gamma (U 0))).comp c₀
  let φ' : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ![c₁, r₁]
  have hpi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ![x 1, (x 1) ^ 2 / x 0 + pSystemPressure alpha gamma (x 0)])
      (ContinuousLinearMap.pi φ') U := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hc₁
    · exact hdiv.add hp
  have hF : HasFDerivAt (pSystemFlux alpha gamma)
      ((toLpCLM 2).comp (ContinuousLinearMap.pi φ')) U :=
    (toLpCLM 2).hasFDerivAt.comp U hpi
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (fderiv ℝ (pSystemFlux alpha gamma) U).toLinearMap =
    pSystemFluxJacobian alpha gamma (U 0) (U 1 / U 0)
  rw [hF.fderiv]
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [pSystemFluxJacobian, φ', r₁, c₀, c₁] <;>
    ring

/-- Right eigenvectors $(1, v \mp c)^T$ of `pSystemFluxJacobian alpha gamma rho v` with
eigenvalues $v \mp c$ whenever $c^2 = p'(\rho)$. -/
theorem pSystemFluxJacobian_mulVec_eigenvec {alpha gamma rho v c : ℝ}
    (hc : c ^ 2 = pSystemPressureDeriv alpha gamma rho) :
    (pSystemFluxJacobian alpha gamma rho v) *ᵥ ![1, v - c] = (v - c) • ![1, v - c] ∧
      (pSystemFluxJacobian alpha gamma rho v) *ᵥ ![1, v + c] = (v + c) • ![1, v + c] := by
  constructor <;>
    · ext i
      fin_cases i
      · simp [pSystemFluxJacobian, Matrix.mulVec, dotProduct]
      · simp [pSystemFluxJacobian, Matrix.mulVec, dotProduct]
        linear_combination -hc

/-- Characteristic polynomial evaluation
$\det(\lambda I_2 - DF(\rho, \rho v)) = (\lambda - (v - c))(\lambda - (v + c))$
whenever $c^2 = p'(\rho)$. -/
theorem pSystemFluxJacobian_charpoly_eval (alpha gamma rho v c lam : ℝ)
    (hc : c ^ 2 = pSystemPressureDeriv alpha gamma rho) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - pSystemFluxJacobian alpha gamma rho v).det =
      (lam - (v - c)) * (lam - (v + c)) := by
  rw [Matrix.det_fin_two]
  simp [pSystemFluxJacobian]
  linear_combination hc

/-- Domain-grounded subcharacteristic speed bound:
for $\alpha > 0$, $\gamma \ge 0$, and positive density $\rho = U_0 > 0$, let $v = U_1 / U_0$ be the
velocity and $c = \sqrt{p'(U_0)}$ be the sound speed (so $v \mp c$ are the eigenvalues of
`fluxJacobianMatrix (pSystemFlux alpha gamma) U`). Whenever $a \ge (|v| + c)^2$, both
characteristic speeds satisfy $|v \mp c| \le \sqrt{a}$ and $(v \mp c)^2 \le a$. -/
theorem pSystem_characteristic_speed_bound (alpha gamma a : ℝ)
    (U : EuclideanSpace ℝ (Fin 2))
    (halpha : 0 < alpha) (hgamma : 0 ≤ gamma) (hrho : 0 < U 0) :
    let v := U 1 / U 0
    let c := Real.sqrt (pSystemPressureDeriv alpha gamma (U 0))
    (|v| + c) ^ 2 ≤ a →
      |v - c| ≤ Real.sqrt a ∧ |v + c| ≤ Real.sqrt a ∧
        (v - c) ^ 2 ≤ a ∧ (v + c) ^ 2 ≤ a := by
  intro v c ha
  have hc : 0 ≤ c := by
    rw [← Real.sqrt_zero]
    exact Real.sqrt_le_sqrt
      (mul_nonneg (mul_nonneg halpha.le hgamma) (Real.rpow_nonneg hrho.le _))
  have hsqrt : |v| + c ≤ Real.sqrt a :=
    (Real.sqrt_sq (add_nonneg (abs_nonneg v) hc)).symm.trans_le (Real.sqrt_le_sqrt ha)
  have hminus : |v - c| ≤ |v| + c := (abs_sub v c).trans_eq (by rw [abs_of_nonneg hc])
  have hplus : |v + c| ≤ |v| + c := (abs_add_le v c).trans_eq (by rw [abs_of_nonneg hc])
  refine ⟨hminus.trans hsqrt, hplus.trans hsqrt, ?_, ?_⟩
  · simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hminus 2).trans ha
  · simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hplus 2).trans ha


/-- Exact Löwner positive-semidefiniteness subcharacteristic condition
`IsSubcharacteristic (pSystemSpeed a) (pSystemFlux alpha gamma) U` ($a I_2 - DF(U)^2 \ge 0$) at rest
($U_1 = 0$) whenever $U_0 > 0$ and $p'(U_0) \le a$. -/
theorem pSystem_isSubcharacteristic_at_rest (alpha gamma a : ℝ)
    (U : EuclideanSpace ℝ (Fin 2))
    (hrho : 0 < U 0) (hm : U 1 = 0)
    (ha : pSystemPressureDeriv alpha gamma (U 0) ≤ a) :
    IsSubcharacteristic (pSystemSpeed a) (pSystemFlux alpha gamma) U := by
  rw [isSubcharacteristic_iff, fluxJacobianMatrix_pSystemFlux alpha gamma hrho.ne']
  have hdiff : relaxationDiagMatrix (pSystemSpeed a) -
      pSystemFluxJacobian alpha gamma (U 0) (U 1 / U 0) ^ 2 =
      (a - pSystemPressureDeriv alpha gamma (U 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relaxationDiagMatrix_def, pSystemSpeed, pSystemFluxJacobian, hm,
        sq, Matrix.mul_apply]
  rw [hdiff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x ↦ ?_⟩
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, star_trivial, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul]
  have hfac : x 0 * ((a - pSystemPressureDeriv alpha gamma (U 0)) * x 0) +
      x 1 * ((a - pSystemPressureDeriv alpha gamma (U 0)) * x 1) =
      (a - pSystemPressureDeriv alpha gamma (U 0)) * (x 0 * x 0 + x 1 * x 1) := by ring
  rw [hfac]
  exact mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-! ### 5.1 Linear Coupling Approaches 1–3 and Inconsistency Proofs -/

/-- Linear relaxation coupling residual (`\eqref{eq:psystemrelaxationcoupling}`):
$\rho_R - \rho_L = 0$, $m_R - m_L - \beta_1 \mathcal{E} = 0$,
$V_{1,R} - V_{1,L} - \beta_2 \mathcal{E} = 0$, $V_{2,R} - V_{2,L} = 0$. -/
noncomputable def pSystemLinearCoupling (beta1 beta2 E : ℝ)
    (QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![QR.1 0 - QL.1 0, QR.1 1 - QL.1 1 - beta1 * E],
   WithLp.toLp 2 ![QR.2 0 - QL.2 0 - beta2 * E, QR.2 1 - QL.2 1])

/-- Constant offset vector $P = (P^U, P^V)$ with $P^U = (0, \beta_1 \mathcal{E})$ and
$P^V = (\beta_2 \mathcal{E}, 0)$ representing `\eqref{eq:psystemrelaxationcoupling}` in the
affine-linear coupling framework. -/
noncomputable def pSystemParamVec (beta1 beta2 E : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![0, beta1 * E], WithLp.toLp 2 ![beta2 * E, 0])

/-- The linear coupling condition `\eqref{eq:psystemrelaxationcoupling}` is an instance of
`affineLinearCoupling` with $B_R = I$, $B_L = I$, and $P = (P^U, P^V)$. -/
theorem pSystemLinearCoupling_eq_affineLinearCoupling (beta1 beta2 E : ℝ)
    (QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    pSystemLinearCoupling beta1 beta2 E QR QL =
      affineLinearCoupling 1 1 (pSystemParamVec beta1 beta2 E) QR QL := by
  rw [affineLinearCoupling_def, applyBlockMatrix_one, applyBlockMatrix_one]
  refine Prod.ext ?_ ?_ <;>
    · ext i
      fin_cases i <;>
        simp [pSystemLinearCoupling, pSystemParamVec]

private theorem pSystem_pos_density_orig_zero {alpha gamma E : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (m0 : ℝ) :
    let UL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, m0]
    let UR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, m0 + E]
    0 < UR 0 ∧ 0 < UL 0 ∧ pSystemOriginalCoupling alpha gamma E UR UL = 0 := by
  intro UL UR
  have hUR : 0 < UR 0 := by simp [UR]
  have hUL : 0 < UL 0 := by simp [UL]
  refine ⟨hUR, hUL, (pSystemOriginalCoupling_eq_zero_iff halpha hgamma hUR.le hUL.le).mpr
    ⟨by simp [UR, UL], by simp [UR, UL]⟩⟩

/-- **Positive-density inconsistency of Coupling Approaches 1–3**:
for $\alpha > 0$, $\gamma > 0$, $\mathcal{E} \neq 0$, and
$(\beta_1, \beta_2) \in \{(1, 0), (0, 1), (1, 1)\}$, the linear coupling condition
`\eqref{eq:psystemrelaxationcoupling}` fails consistency with `\eqref{eq:psystemjumpcondition}`
even when restricted to physical states $U_R, U_L$ with strictly positive densities
$\rho_R > 0$ and $\rho_L > 0$. -/
theorem pSystem_approaches123_inconsistent_on_pos_density {alpha gamma E beta1 beta2 : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hE : E ≠ 0)
    (hbeta : (beta1, beta2) ∈ ({(1, 0), (0, 1), (1, 1)} : Set (ℝ × ℝ))) :
    ¬ (∀ UR UL : EuclideanSpace ℝ (Fin 2), 0 < UR 0 → 0 < UL 0 →
      (pSystemOriginalCoupling alpha gamma E UR UL = 0 ↔
        pSystemLinearCoupling beta1 beta2 E
          (UR, pSystemFlux alpha gamma UR) (UL, pSystemFlux alpha gamma UL) = 0)) := by
  intro hcons
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hbeta
  obtain ⟨hUR0, hUL0, horig0⟩ := pSystem_pos_density_orig_zero halpha hgamma (E := E) 0
  let UL0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let UR0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0 + E]
  rcases hbeta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hV1 := congr_arg
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 0)
      ((hcons UR0 UL0 hUR0 hUL0).mp horig0)
    simp only [pSystemLinearCoupling, pSystemFlux_apply_zero, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Prod.snd_zero, PiLp.zero_apply, UR0, UL0] at hV1
    exact hE (by linarith)
  · have hm := congr_arg
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 1)
      ((hcons UR0 UL0 hUR0 hUL0).mp horig0)
    simp only [pSystemLinearCoupling, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_zero,
      PiLp.zero_apply, UR0, UL0] at hm
    exact hE (by linarith)
  · by_cases hE2 : E = -2
    · have hV2 := congr_arg
        (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 1)
        ((hcons UR0 UL0 hUR0 hUL0).mp horig0)
      simp only [pSystemLinearCoupling, pSystemFlux_apply_one, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Prod.snd_zero, PiLp.zero_apply, UR0, UL0, hE2] at hV2
      norm_num at hV2
    · obtain ⟨hUR1, hUL1, horig1⟩ := pSystem_pos_density_orig_zero halpha hgamma (E := E) 1
      let UL1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
      let UR1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 + E]
      have hV2 := congr_arg
        (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 1)
        ((hcons UR1 UL1 hUR1 hUL1).mp horig1)
      simp only [pSystemLinearCoupling, pSystemFlux_apply_one, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Prod.snd_zero, PiLp.zero_apply, UR1, UL1] at hV2
      have hquad : E * (2 + E) = 0 := by linarith
      rcases mul_eq_zero.mp hquad with rfl | h0
      · exact hE rfl
      · exact hE2 (by linarith)

/-- **Inconsistency of Coupling Approach 1 ($\beta_1 = 1, \beta_2 = 0$)**:
for any $\alpha > 0, \gamma > 0$ and any $\mathcal{E} \neq 0$, linear coupling Approach 1 is
inconsistent with the original $p$-system coupling `\eqref{eq:psystemjumpcondition}`
in the sense of `\label{def:consistency}`. -/
theorem pSystem_approach1_inconsistent {alpha gamma E : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hE : E ≠ 0) :
    ¬ IsConsistentCoupling
      (pSystemFlux alpha gamma)
      (pSystemFlux alpha gamma)
      (pSystemOriginalCoupling alpha gamma E)
      (fun QR QL ↦ prodToVec (pSystemLinearCoupling 1 0 E QR QL)) := by
  intro hcons
  refine pSystem_approaches123_inconsistent_on_pos_density
    (beta1 := 1) (beta2 := 0) halpha hgamma hE (by simp) fun UR UL _ _ ↦ ?_
  simpa only [prodToVec_eq_zero_iff] using hcons UR UL

/-- **Inconsistency of Coupling Approach 2 ($\beta_1 = 0, \beta_2 = 1$)**:
for any $\alpha > 0, \gamma > 0$ and any $\mathcal{E} \neq 0$, linear coupling Approach 2 is
inconsistent with the original $p$-system coupling `\eqref{eq:psystemjumpcondition}`
in the sense of `\label{def:consistency}`. -/
theorem pSystem_approach2_inconsistent {alpha gamma E : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hE : E ≠ 0) :
    ¬ IsConsistentCoupling
      (pSystemFlux alpha gamma)
      (pSystemFlux alpha gamma)
      (pSystemOriginalCoupling alpha gamma E)
      (fun QR QL ↦ prodToVec (pSystemLinearCoupling 0 1 E QR QL)) := by
  intro hcons
  refine pSystem_approaches123_inconsistent_on_pos_density
    (beta1 := 0) (beta2 := 1) halpha hgamma hE (by simp) fun UR UL _ _ ↦ ?_
  simpa only [prodToVec_eq_zero_iff] using hcons UR UL

/-- **Inconsistency of Coupling Approach 3 ($\beta_1 = 1, \beta_2 = 1$)**:
for any $\alpha > 0, \gamma > 0$ and any $\mathcal{E} \neq 0$, linear coupling Approach 3
imposes $v_R = v_L$ in the limit and therefore fails consistency with the original
$p$-system coupling `\eqref{eq:psystemjumpcondition}`. -/
theorem pSystem_approach3_inconsistent {alpha gamma E : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma) (hE : E ≠ 0) :
    ¬ IsConsistentCoupling
      (pSystemFlux alpha gamma)
      (pSystemFlux alpha gamma)
      (pSystemOriginalCoupling alpha gamma E)
      (fun QR QL ↦ prodToVec (pSystemLinearCoupling 1 1 E QR QL)) := by
  intro hcons
  refine pSystem_approaches123_inconsistent_on_pos_density
    (beta1 := 1) (beta2 := 1) halpha hgamma hE (by simp) fun UR UL _ _ ↦ ?_
  simpa only [prodToVec_eq_zero_iff] using hcons UR UL



/-! ### 5.1 Nonlinear Coupling Approach 4 and Consistency -/

/-- Exact momentum-flux jump identity: when $\rho_R = \rho_L \neq 0$ and
$m_R = m_L + \mathcal{E}$,
$m_R^2 / \rho_R + p(\rho_R) = m_L^2 / \rho_L + p(\rho_L) + \mathcal{E}(2 m_L + \mathcal{E})/\rho_L$.
-/
theorem pSystem_momentumFlux_jump_identity {alpha gamma E rhoR mR rhoL mL : ℝ}
    (hrho : rhoR = rhoL) (hrhoL : rhoL ≠ 0) (hm : mR = mL + E) :
    mR ^ 2 / rhoR + pSystemPressure alpha gamma rhoR =
      mL ^ 2 / rhoL + pSystemPressure alpha gamma rhoL + E * (2 * mL + E) / rhoL := by
  subst hrho hm; unfold pSystemPressure; field_simp [hrhoL]; ring

/-- Nonlinear $V$-jump term $g^V(U_L) = \mathcal{E}(0,\; (2 m_L + \mathcal{E}) / \rho_L)^T$
for Coupling Approach 4 (`\eqref{eq:nonlinearV2condition}`). -/
noncomputable def pSystemNonlinearJump (E : ℝ)
    (UL : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, E * (2 * UL 1 + E) / UL 0]

/-- Nonlinear Coupling Approach 4 residual (`\eqref{eq:nonlinearV2condition}`):
$\rho_R - \rho_L = 0$, $m_R - m_L - \mathcal{E} = 0$, $V_{1,R} - V_{1,L} - \mathcal{E} = 0$,
and $V_{2,R} - V_{2,L} - \mathcal{E}(2 m_L + \mathcal{E}) / \rho_L = 0$. -/
noncomputable def pSystemNonlinearCoupling (E : ℝ)
    (QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![QR.1 0 - QL.1 0, QR.1 1 - QL.1 1 - E],
   WithLp.toLp 2 ![QR.2 0 - QL.2 0 - E,
     QR.2 1 - QL.2 1 - E * (2 * QL.1 1 + E) / QL.1 0])

/-- Decomposition of Approach 4's nonlinear coupling residual into the Approach 3 linear
coupling residual minus `(0, g^V(U_L))` (`\eqref{eq:psystemrelaxationcoupling}` and
`\eqref{eq:nonlinearV2condition}`). -/
theorem pSystemNonlinearCoupling_eq (E : ℝ)
    (QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    pSystemNonlinearCoupling E QR QL =
      pSystemLinearCoupling 1 1 E QR QL - (0, pSystemNonlinearJump E QL.1) := by
  refine Prod.ext ?_ ?_ <;>
    · ext i
      fin_cases i <;>
        simp [pSystemNonlinearCoupling, pSystemLinearCoupling, pSystemNonlinearJump]

/-- **Consistency of Coupling Approach 4**: for $\alpha > 0, \gamma > 0$ and all physical states
$U_R, U_L$ with positive densities $\rho_R > 0$ and $\rho_L > 0$, the original $p$-system
coupling condition `\eqref{eq:psystemjumpcondition}` holds if and only if the nonlinear
relaxation coupling condition `\eqref{eq:nonlinearV2condition}` holds on the equilibrium
states $(U_R, F(U_R))$ and $(U_L, F(U_L))$. -/
theorem pSystem_approach4_consistent_on_pos_density {alpha gamma E : ℝ}
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    {UR UL : EuclideanSpace ℝ (Fin 2)}
    (hUR : 0 < UR 0) (hUL : 0 < UL 0) :
    pSystemOriginalCoupling alpha gamma E UR UL = 0 ↔
      pSystemNonlinearCoupling E
        (UR, pSystemFlux alpha gamma UR) (UL, pSystemFlux alpha gamma UL) = 0 := by
  rw [pSystemOriginalCoupling_eq_zero_iff halpha hgamma hUR.le hUL.le]
  constructor
  · rintro ⟨hm, hrho⟩
    have hV2 := pSystem_momentumFlux_jump_identity (alpha := alpha) (gamma := gamma)
      hrho hUL.ne' hm
    refine Prod.ext (by ext i; fin_cases i <;> simp [pSystemNonlinearCoupling, hrho, hm]) ?_
    ext i
    fin_cases i
    · simp [pSystemNonlinearCoupling, hm]
    · simp [pSystemNonlinearCoupling, pSystemFlux_apply_one]
      linarith
  · intro h
    have h0 := congr_arg
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 0) h
    have h1 := congr_arg
      (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 1) h
    simp only [pSystemNonlinearCoupling, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_zero, PiLp.zero_apply] at h0 h1
    exact ⟨by linarith, by linarith⟩


/-! ### 5.2 Explicit Riemann Solvers for Approaches 1–4 -/

/-- Wave-strength parameter $\Sigma^-$ for linear Approaches 1–3
(`\eqref{eq:psystemrelaxationcouplingsigma}`). -/
noncomputable def pSystemLinearSigmaMinus (a beta1 beta2 E : ℝ)
    (Q₀ : StatePair 2) : EuclideanSpace ℝ (Fin 2) :=
  let PU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, beta1 * E]
  let PV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![beta2 * E, 0]
  (-(1 / 2 * Real.sqrt a)) • (PU + Q₀.2.1 - Q₀.1.1) +
    (1 / 2 : ℝ) • (PV + Q₀.2.2 - Q₀.1.2)

/-- Wave-strength parameter $\Sigma^+$ for linear Approaches 1–3
(`\eqref{eq:psystemrelaxationcouplingsigma}`). -/
noncomputable def pSystemLinearSigmaPlus (a beta1 beta2 E : ℝ)
    (Q₀ : StatePair 2) : EuclideanSpace ℝ (Fin 2) :=
  let PU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, beta1 * E]
  let PV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![beta2 * E, 0]
  (-(1 / 2 * Real.sqrt a)) • (PU + Q₀.2.1 - Q₀.1.1) -
    (1 / 2 : ℝ) • (PV + Q₀.2.2 - Q₀.1.2)

/-- Explicit coupling data $(Q_R, Q_L) = ((U_R, V_R), (U_L, V_L))$ produced by the Riemann
solver for linear Approaches 1–3 (`\eqref{eq:psystemrelaxationcouplingdata}`). -/
noncomputable def pSystemLinearRiemannSolver (a beta1 beta2 E : ℝ)
    (Q₀ : StatePair 2) : StatePair 2 :=
  let PU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, beta1 * E]
  let PV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![beta2 * E, 0]
  let invS : ℝ := 1 / (2 * Real.sqrt a)
  let halfS : ℝ := Real.sqrt a / 2
  let UR := (1 / 2 : ℝ) • (Q₀.1.1 + Q₀.2.1 + PU) - invS • (Q₀.2.2 - Q₀.1.2 + PV)
  let UL := (1 / 2 : ℝ) • (Q₀.1.1 + Q₀.2.1 - PU) - invS • (Q₀.2.2 - Q₀.1.2 + PV)
  let VR := halfS • (Q₀.1.1 - Q₀.2.1 - PU) + (1 / 2 : ℝ) • (Q₀.2.2 + Q₀.1.2 + PV)
  let VL := halfS • (Q₀.1.1 - Q₀.2.1 - PU) + (1 / 2 : ℝ) • (Q₀.2.2 + Q₀.1.2 - PV)
  ((UR, VR), (UL, VL))

/-- Explicit inverse matrix $B^{-1} = -\begin{pmatrix} \frac{1}{2}\sqrt{A} & -\frac{1}{2} I \\
\frac{1}{2}\sqrt{A} & \frac{1}{2} I \end{pmatrix}$ for $B_R = B_L = I$, $A = a I_2$. -/
noncomputable def pSystemLinearSystemMatrixInv (a : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  -Matrix.fromBlocks
    (relaxationDiagMatrix (fun _ ↦ Real.sqrt a / 2))
    (-(1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (relaxationDiagMatrix (fun _ ↦ Real.sqrt a / 2))
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- For $a > 0$, the linear system matrix $B = B_R \tilde{R}^- - B_L \tilde{R}^+$
and `pSystemLinearSystemMatrixInv a` are two-sided matrix inverses. -/
theorem pSystem_linearSystemMatrix_mul_inv {a : ℝ} (ha : 0 < a) :
    linearCouplingSystemMatrix (pSystemSpeed a) (pSystemSpeed a) 1 1 *
        pSystemLinearSystemMatrixInv a = 1 ∧
      pSystemLinearSystemMatrixInv a *
        linearCouplingSystemMatrix (pSystemSpeed a) (pSystemSpeed a) 1 1 = 1 := by
  have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  constructor <;>
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [linearCouplingSystemMatrix_def, pSystemLinearSystemMatrixInv, pSystemSpeed,
          truncatedRightEigMinus_def, truncatedRightEigPlus_def, relaxationInvSqrtMatrix_def,
          relaxationDiagMatrix_def, Matrix.mul_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
        field_simp [hsqrt_ne] <;>
        ring

/-- For $a > 0$, `pSystemLinearRiemannSolver a beta1 beta2 E Q₀` is a half-Riemann solution
from $Q_0$ satisfying `pSystemLinearCoupling beta1 beta2 E QR QL = 0`. -/
theorem pSystemLinearRiemannSolver_isHalfRiemannSolution {a : ℝ} (ha : 0 < a)
    (beta1 beta2 E : ℝ) (Q₀ : StatePair 2) :
    let sol := pSystemLinearRiemannSolver a beta1 beta2 E Q₀
    IsHalfRiemannSolution (pSystemSpeed a) (pSystemSpeed a)
      (fun QR QL ↦ prodToVec (pSystemLinearCoupling beta1 beta2 E QR QL))
      Q₀.1 Q₀.2 sol.1 sol.2 ∧
      pSystemLinearCoupling beta1 beta2 E sol.1 sol.2 = 0 := by
  have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hcpl : pSystemLinearCoupling beta1 beta2 E
      (pSystemLinearRiemannSolver a beta1 beta2 E Q₀).1
      (pSystemLinearRiemannSolver a beta1 beta2 E Q₀).2 = 0 := by
    refine Prod.ext ?_ ?_ <;>
      · ext i
        fin_cases i <;>
          simp [pSystemLinearCoupling, pSystemLinearRiemannSolver] <;>
          field_simp [hsqrt_ne] <;>
          ring
  refine ⟨(isHalfRiemannSolution_iff_exists_paramCoupling (pSystemSpeed a) (pSystemSpeed a)
    (fun QR QL ↦ prodToVec (pSystemLinearCoupling beta1 beta2 E QR QL)) Q₀
    (pSystemLinearRiemannSolver a beta1 beta2 E Q₀).1
    (pSystemLinearRiemannSolver a beta1 beta2 E Q₀).2).mpr
    ⟨(pSystemLinearSigmaMinus a beta1 beta2 E Q₀,
      pSystemLinearSigmaPlus a beta1 beta2 E Q₀), ?_, ?_⟩, hcpl⟩
  · refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      · ext i
        fin_cases i <;>
          simp [pSystemLinearRiemannSolver, pSystemLinearSigmaMinus, pSystemLinearSigmaPlus,
            laxStatePair_def, laxStateMinus_def, laxStatePlus_def, pSystemSpeed, mulDiagVec_def] <;>
          field_simp [hsqrt_ne] <;>
          ring
  · dsimp only [paramCoupling_def, laxStatePair_def]
    rw [prodToVec_eq_zero_iff]
    refine Prod.ext ?_ ?_ <;>
      · ext i
        fin_cases i <;>
          simp [pSystemLinearCoupling, pSystemLinearSigmaMinus, pSystemLinearSigmaPlus,
            laxStateMinus_def, laxStatePlus_def, pSystemSpeed, mulDiagVec_def] <;>
          field_simp [hsqrt_ne] <;>
          ring


/-- **Uniqueness of the linear Riemann solver (Approaches 1–3)**:
for $a > 0$, any half-Riemann solution $(Q_R, Q_L)$ from $Q_0$ for
`pSystemLinearCoupling beta1 beta2 E` coincides with
`pSystemLinearRiemannSolver a beta1 beta2 E Q₀`. -/
theorem pSystemLinearRiemannSolver_unique {a : ℝ} (ha : 0 < a)
    (beta1 beta2 E : ℝ) (Q₀ : StatePair 2)
    (QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (hhr : IsHalfRiemannSolution (pSystemSpeed a) (pSystemSpeed a)
      (fun QR' QL' ↦ prodToVec (pSystemLinearCoupling beta1 beta2 E QR' QL'))
      Q₀.1 Q₀.2 QR QL) :
    (QR, QL) = pSystemLinearRiemannSolver a beta1 beta2 E Q₀ := by
  let _ : Invertible (linearCouplingSystemMatrix (pSystemSpeed a) (pSystemSpeed a) 1 1) :=
    ⟨pSystemLinearSystemMatrixInv a,
      (pSystem_linearSystemMatrix_mul_inv ha).2,
      (pSystem_linearSystemMatrix_mul_inv ha).1⟩
  have hcpl_eq :
      (fun QR' QL' ↦ prodToVec (pSystemLinearCoupling beta1 beta2 E QR' QL')) =
      (fun QR' QL' ↦ prodToVec
        (affineLinearCoupling 1 1 (pSystemParamVec beta1 beta2 E) QR' QL')) := by
    funext QR' QL'
    rw [pSystemLinearCoupling_eq_affineLinearCoupling]
  rw [hcpl_eq] at hhr
  have hsol := (pSystemLinearRiemannSolver_isHalfRiemannSolution ha beta1 beta2 E Q₀).1
  rw [hcpl_eq] at hsol
  have hiff := affineLinearRiemannSolver_unique_iff
    (pSystemSpeed a) (pSystemSpeed a) 1 1 (pSystemParamVec beta1 beta2 E) Q₀
  exact ((hiff QR QL).mp hhr).trans ((hiff _ _).mp hsol).symm

private theorem contDiff_sp11 (i : Fin 2) : ContDiff ℝ 1 (fun q : StatePair 2 ↦ q.1.1 i) :=
  (lpCoordCLM 2 i).contDiff.comp (contDiff_fst.comp contDiff_fst)

private theorem contDiff_sp12 (i : Fin 2) : ContDiff ℝ 1 (fun q : StatePair 2 ↦ q.1.2 i) :=
  (lpCoordCLM 2 i).contDiff.comp (contDiff_snd.comp contDiff_fst)

private theorem contDiff_sp21 (i : Fin 2) : ContDiff ℝ 1 (fun q : StatePair 2 ↦ q.2.1 i) :=
  (lpCoordCLM 2 i).contDiff.comp (contDiff_fst.comp contDiff_snd)

private theorem contDiff_sp22 (i : Fin 2) : ContDiff ℝ 1 (fun q : StatePair 2 ↦ q.2.2 i) :=
  (lpCoordCLM 2 i).contDiff.comp (contDiff_snd.comp contDiff_snd)


private theorem isBigO_sub_of_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {q₀ : E} {Qₜ : ℝ → E}
    (hf : DifferentiableAt ℝ f q₀)
    (hexp : (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id) :
    (fun eps ↦ f (Qₜ eps) - f q₀) =O[𝓝[>] (0 : ℝ)] id := by
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hQ_tendsto : Tendsto Qₜ (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    have h1 := (hexp.trans_tendsto hid).add (tendsto_const_nhds (x := q₀))
    simpa only [sub_add_cancel, zero_add] using h1
  exact (hf.hasFDerivAt.isBigO_sub.comp_tendsto hQ_tendsto).trans hexp

/-- Smoothness (`ContDiff ℝ 1`) of the explicit Riemann solver `pSystemLinearRiemannSolver`
for linear Approaches 1–3. -/
theorem contDiff_pSystemLinearRiemannSolver (a beta1 beta2 E : ℝ) :
    ContDiff ℝ 1 (pSystemLinearRiemannSolver a beta1 beta2 E) := by
  have h11_0 := contDiff_sp11 0
  have h11_1 := contDiff_sp11 1
  have h12_0 := contDiff_sp12 0
  have h12_1 := contDiff_sp12 1
  have h21_0 := contDiff_sp21 0
  have h21_1 := contDiff_sp21 1
  have h22_0 := contDiff_sp22 0
  have h22_1 := contDiff_sp22 1
  refine contDiff_statePair2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [pSystemLinearRiemannSolver, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      fun_prop

/-- **Limit Riemann solver regularity for linear Approaches 1–3**:
for $a > 0$, whenever $Q_0(\varepsilon) = q_0 + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$,
the linear Riemann solver satisfies
$\mathcal{RS}(Q_0(\varepsilon)) = \mathcal{RS}(q_0) + \mathcal{O}(\varepsilon)$ and the limit
state `sol = RS(q₀)` satisfies `pSystemLinearCoupling beta1 beta2 E sol.1 sol.2 = 0`. -/
theorem pSystemLinearRiemannSolver_isBigO {a : ℝ} (ha : 0 < a)
    (beta1 beta2 E : ℝ) (q₀ : StatePair 2) (Qₜ : ℝ → StatePair 2)
    (hexp : (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id) :
    let sol := pSystemLinearRiemannSolver a beta1 beta2 E q₀
    (fun eps ↦ pSystemLinearRiemannSolver a beta1 beta2 E (Qₜ eps) - sol)
      =O[𝓝[>] (0 : ℝ)] id ∧
      pSystemLinearCoupling beta1 beta2 E sol.1 sol.2 = 0 :=
  ⟨isBigO_sub_of_differentiableAt
    ((contDiff_pSystemLinearRiemannSolver a beta1 beta2 E).differentiable one_ne_zero q₀) hexp,
    (pSystemLinearRiemannSolver_isHalfRiemannSolution ha beta1 beta2 E q₀).2⟩

/-- Left interface density $\rho_L(Q_0) = \frac{1}{2}(\rho_0^- + \rho_0^+) -
\frac{1}{2\sqrt{a}}(V_{1,0}^+ - V_{1,0}^- + \mathcal{E})$ determined by the first component
of `\eqref{eq:solve4Vcomponents}` in Coupling Approach 4. -/
noncomputable def pSystemNonlinearRhoL (a E : ℝ) (Q₀ : StatePair 2) : ℝ :=
  (Q₀.1.1 0 + Q₀.2.1 0) / 2 - (Q₀.2.2 0 - Q₀.1.2 0 + E) / (2 * Real.sqrt a)

/-- Explicit wave-strength vector $\Sigma^+ = (\sigma_1^+, \sigma_2^+)^T$ for nonlinear
Coupling Approach 4 obtained by solving the triangular system
`\eqref{eq:solve4Vcomponents}`. -/
noncomputable def pSystemNonlinearSigmaPlus (a E : ℝ)
    (Q₀ : StatePair 2) : EuclideanSpace ℝ (Fin 2) :=
  let s := Real.sqrt a
  let rhoL := pSystemNonlinearRhoL a E Q₀
  let sigma1 := (s * (Q₀.1.1 0 - Q₀.2.1 0) - (Q₀.2.2 0 - Q₀.1.2 0 + E)) / 2
  let num2 := s * (Q₀.1.1 1 - Q₀.2.1 1 - E) - (Q₀.2.2 1 - Q₀.1.2 1) -
    E * (2 * Q₀.2.1 1 + E) / rhoL
  let den2 := 2 * (1 + E / (s * rhoL))
  WithLp.toLp 2 ![sigma1, num2 / den2]

/-- Explicit wave-strength vector $\Sigma^- = \sqrt{A}(U_0^- - U_0^+ - P^U) - \Sigma^+$
for nonlinear Coupling Approach 4 (`\eqref{eq:solve4Ucomponents}`). -/
noncomputable def pSystemNonlinearSigmaMinus (a E : ℝ)
    (Q₀ : StatePair 2) : EuclideanSpace ℝ (Fin 2) :=
  let PU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, E]
  mulDiagVec (fun _ ↦ Real.sqrt a) (Q₀.1.1 - Q₀.2.1 - PU) -
    pSystemNonlinearSigmaPlus a E Q₀

/-- Explicit Riemann solver $(Q_R, Q_L)$ for nonlinear Coupling Approach 4. -/
noncomputable def pSystemNonlinearRiemannSolver (a E : ℝ)
    (Q₀ : StatePair 2) : StatePair 2 :=
  laxStatePair (pSystemSpeed a) (pSystemSpeed a) Q₀
    (pSystemNonlinearSigmaMinus a E Q₀, pSystemNonlinearSigmaPlus a E Q₀)

private theorem pSystemNonlinear_den2_ne_zero {a E R : ℝ}
    (ha : Real.sqrt a ≠ 0) (hR : R ≠ 0) (hden : Real.sqrt a * R + E ≠ 0) :
    2 * (1 + E / (Real.sqrt a * R)) ≠ 0 := by
  have h1 : 1 + E / (Real.sqrt a * R) = (Real.sqrt a * R + E) / (Real.sqrt a * R) := by
    field_simp [ha, hR]
  rw [h1]
  exact mul_ne_zero two_ne_zero (div_ne_zero hden (mul_ne_zero ha hR))

/-- Whenever $a > 0$, $\rho_L(Q_0) \neq 0$, and $\sqrt{a}\,\rho_L(Q_0) + \mathcal{E} \neq 0$,
the explicit Riemann solver `pSystemNonlinearRiemannSolver a E Q₀` produces a half-Riemann
solution satisfying the nonlinear coupling condition `\eqref{eq:nonlinearV2condition}`. -/
theorem pSystemNonlinearRiemannSolver_isHalfRiemannSolution {a E : ℝ} (ha : 0 < a)
    (Q₀ : StatePair 2)
    (hrhoL : pSystemNonlinearRhoL a E Q₀ ≠ 0)
    (hden : Real.sqrt a * pSystemNonlinearRhoL a E Q₀ + E ≠ 0) :
    let sol := pSystemNonlinearRiemannSolver a E Q₀
    IsHalfRiemannSolution (pSystemSpeed a) (pSystemSpeed a)
      (fun QR QL ↦ prodToVec (pSystemNonlinearCoupling E QR QL))
      Q₀.1 Q₀.2 sol.1 sol.2 ∧
      pSystemNonlinearCoupling E sol.1 sol.2 = 0 := by
  have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hden2_ne := pSystemNonlinear_den2_ne_zero hsqrt_ne hrhoL hden
  have hcpl : pSystemNonlinearCoupling E
      (pSystemNonlinearRiemannSolver a E Q₀).1
      (pSystemNonlinearRiemannSolver a E Q₀).2 = 0 := by
    have hrho_eq : (pSystemNonlinearRiemannSolver a E Q₀).2.1 0 = pSystemNonlinearRhoL a E Q₀ := by
      simp only [pSystemNonlinearRiemannSolver, pSystemNonlinearSigmaPlus, pSystemNonlinearRhoL,
        laxStatePair_def, laxStatePlus_def, pSystemSpeed, mulDiagVec_def, PiLp.add_apply,
        Matrix.cons_val_zero]
      field_simp [hsqrt_ne]
      ring
    refine Prod.ext (by
      ext i
      fin_cases i <;>
        simp [pSystemNonlinearCoupling, pSystemNonlinearRiemannSolver,
          pSystemNonlinearSigmaMinus, pSystemNonlinearSigmaPlus, laxStatePair_def,
          laxStateMinus_def, laxStatePlus_def, pSystemSpeed, mulDiagVec_def] <;>
        field_simp [hsqrt_ne] <;>
        ring) ?_
    ext i
    fin_cases i
    · simp [pSystemNonlinearCoupling, pSystemNonlinearRiemannSolver,
        pSystemNonlinearSigmaMinus, pSystemNonlinearSigmaPlus, pSystemNonlinearRhoL,
        laxStatePair_def, laxStateMinus_def, laxStatePlus_def, pSystemSpeed, mulDiagVec_def]
      field_simp [hsqrt_ne]
      ring
    · have hrho_eq' :
          Q₀.2.1 0 + (Real.sqrt a)⁻¹ * (pSystemNonlinearSigmaPlus a E Q₀) 0 =
            pSystemNonlinearRhoL a E Q₀ := hrho_eq
      have h_val :
          (pSystemNonlinearCoupling E
            (pSystemNonlinearRiemannSolver a E Q₀).1
            (pSystemNonlinearRiemannSolver a E Q₀).2).2 1 =
          (Q₀.1.2 1 + (pSystemNonlinearSigmaMinus a E Q₀) 1) -
            (Q₀.2.2 1 + (pSystemNonlinearSigmaPlus a E Q₀) 1) -
            E * (2 * (Q₀.2.1 1 + (Real.sqrt a)⁻¹ * (pSystemNonlinearSigmaPlus a E Q₀) 1) + E) /
              pSystemNonlinearRhoL a E Q₀ := by
        simp [pSystemNonlinearCoupling, pSystemNonlinearRiemannSolver, laxStatePair_def,
          laxStateMinus_def, laxStatePlus_def, pSystemSpeed, mulDiagVec_def, hrho_eq']
      simp only [Prod.snd_zero, PiLp.zero_apply]
      change (pSystemNonlinearCoupling E
        (pSystemNonlinearRiemannSolver a E Q₀).1
        (pSystemNonlinearRiemannSolver a E Q₀).2).2 1 = 0
      rw [h_val]
      simp only [pSystemNonlinearSigmaMinus, pSystemNonlinearSigmaPlus, mulDiagVec_def,
        PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hrho_ne := hrhoL
      have hden2_ne' := hden2_ne
      have hden' := hden
      generalize pSystemNonlinearRhoL a E Q₀ = R at hrho_ne hden2_ne' hden' ⊢
      field_simp [hsqrt_ne, hrho_ne, hden2_ne', hden']
      ring
  refine ⟨(isHalfRiemannSolution_iff_exists_paramCoupling (pSystemSpeed a) (pSystemSpeed a)
    (fun QR QL ↦ prodToVec (pSystemNonlinearCoupling E QR QL)) Q₀
    (pSystemNonlinearRiemannSolver a E Q₀).1
    (pSystemNonlinearRiemannSolver a E Q₀).2).mpr
    ⟨(pSystemNonlinearSigmaMinus a E Q₀, pSystemNonlinearSigmaPlus a E Q₀), rfl, ?_⟩, hcpl⟩
  dsimp only [paramCoupling_def, laxStatePair_def]
  rwa [prodToVec_eq_zero_iff]

/-- **Uniqueness of the nonlinear Approach 4 Riemann solver**: under $a > 0$,
$\rho_L(Q_0) \neq 0$, and $\sqrt{a}\,\rho_L(Q_0) + \mathcal{E} \neq 0$, any half-Riemann
solution $(Q_R, Q_L)$ from $Q_0$ satisfying `pSystemNonlinearCoupling E QR QL = 0` must equal
`pSystemNonlinearRiemannSolver a E Q₀`. -/
theorem pSystemNonlinearRiemannSolver_unique {a E : ℝ} (ha : 0 < a)
    (Q₀ : StatePair 2)
    (QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (hrhoL : pSystemNonlinearRhoL a E Q₀ ≠ 0)
    (hden : Real.sqrt a * pSystemNonlinearRhoL a E Q₀ + E ≠ 0)
    (hhr : IsHalfRiemannSolution (pSystemSpeed a) (pSystemSpeed a)
      (fun QR QL ↦ prodToVec (pSystemNonlinearCoupling E QR QL)) Q₀.1 Q₀.2 QR QL)
    (hcpl : pSystemNonlinearCoupling E QR QL = 0) :
    (QR, QL) = pSystemNonlinearRiemannSolver a E Q₀ := by
  have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  obtain ⟨⟨sm, sp⟩, hpair, _⟩ :=
    (isHalfRiemannSolution_iff_exists_paramCoupling (pSystemSpeed a) (pSystemSpeed a)
      (fun QR QL ↦ prodToVec (pSystemNonlinearCoupling E QR QL)) Q₀ QR QL).mp hhr
  have hQR : QR = laxStateMinus (pSystemSpeed a) Q₀.1 sm := (congr_arg Prod.fst hpair).symm
  have hQL : QL = laxStatePlus (pSystemSpeed a) Q₀.2 sp := (congr_arg Prod.snd hpair).symm
  have hc0 := congr_arg
    (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 0) hcpl
  have hc1 := congr_arg
    (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.1 1) hcpl
  have hc2 := congr_arg
    (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) hcpl
  have hc3 := congr_arg
    (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) hcpl
  simp only [pSystemNonlinearCoupling, hQR, hQL, laxStateMinus_def, laxStatePlus_def, pSystemSpeed,
    mulDiagVec_def, PiLp.sub_apply, PiLp.add_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.fst_zero, Prod.snd_zero,
    PiLp.zero_apply] at hc0 hc1 hc2 hc3
  have hsm0 : sm 0 = Real.sqrt a * (Q₀.1.1 0 - Q₀.2.1 0) - sp 0 := by
    field_simp [hsqrt_ne] at hc0; linarith
  have hsm1 : sm 1 = Real.sqrt a * (Q₀.1.1 1 - Q₀.2.1 1 - E) - sp 1 := by
    field_simp [hsqrt_ne] at hc1; linarith
  have hsp0 : sp 0 = (pSystemNonlinearSigmaPlus a E Q₀) 0 := by
    simp only [pSystemNonlinearSigmaPlus, PiLp.toLp_apply, Matrix.cons_val_zero]
    linarith [hsm0, hc2]
  have hrho_sp : Q₀.2.1 0 + (Real.sqrt a)⁻¹ * sp 0 = pSystemNonlinearRhoL a E Q₀ := by
    rw [hsp0]
    simp only [pSystemNonlinearSigmaPlus, pSystemNonlinearRhoL, PiLp.toLp_apply,
      Matrix.cons_val_zero]
    field_simp [hsqrt_ne]; ring
  rw [hrho_sp] at hc3
  have hden2_ne := pSystemNonlinear_den2_ne_zero hsqrt_ne hrhoL hden
  have hsp1 : sp 1 = (pSystemNonlinearSigmaPlus a E Q₀) 1 := by
    simp only [pSystemNonlinearSigmaPlus, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [eq_div_iff hden2_ne]
    rw [hsm1] at hc3
    field_simp [hsqrt_ne, hrhoL] at hc3 ⊢
    linarith
  have hsp_eq : sp = pSystemNonlinearSigmaPlus a E Q₀ := by
    ext i; fin_cases i <;> [exact hsp0; exact hsp1]
  have hsm_eq : sm = pSystemNonlinearSigmaMinus a E Q₀ := by
    ext i; fin_cases i <;> simp [pSystemNonlinearSigmaMinus, hsp_eq, hsm0, hsm1]
  rw [← hpair, pSystemNonlinearRiemannSolver, hsm_eq, hsp_eq]

private theorem contDiff_pSystemNonlinearRhoL (a E : ℝ) :
    ContDiff ℝ 1 (pSystemNonlinearRhoL a E) := by
  have h11 := contDiff_sp11 0; have h21 := contDiff_sp21 0
  have h22 := contDiff_sp22 0; have h12 := contDiff_sp12 0
  unfold pSystemNonlinearRhoL; fun_prop

private theorem contDiffAt_pSystemNonlinearSigmaPlus {a : ℝ} (ha : 0 < a)
    (E : ℝ) {q₀ : StatePair 2}
    (hrhoL : pSystemNonlinearRhoL a E q₀ ≠ 0)
    (hden : Real.sqrt a * pSystemNonlinearRhoL a E q₀ + E ≠ 0) :
    ContDiffAt ℝ 1 (pSystemNonlinearSigmaPlus a E) q₀ := by
  have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsrho_ne : Real.sqrt a * pSystemNonlinearRhoL a E q₀ ≠ 0 := mul_ne_zero hsqrt_ne hrhoL
  have hden2_ne := pSystemNonlinear_den2_ne_zero hsqrt_ne hrhoL hden
  refine contDiffAt_euclidean2 ?_ ?_
  · simp only [pSystemNonlinearSigmaPlus, PiLp.toLp_apply, Matrix.cons_val_zero]
    have h11 := (contDiff_sp11 0).contDiffAt (x := q₀)
    have h21 := (contDiff_sp21 0).contDiffAt (x := q₀)
    have h22 := (contDiff_sp22 0).contDiffAt (x := q₀)
    have h12 := (contDiff_sp12 0).contDiffAt (x := q₀)
    fun_prop
  · simp only [pSystemNonlinearSigmaPlus, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h11 := (contDiff_sp11 1).contDiffAt (x := q₀)
    have h21 := (contDiff_sp21 1).contDiffAt (x := q₀)
    have h22 := (contDiff_sp22 1).contDiffAt (x := q₀)
    have h12 := (contDiff_sp12 1).contDiffAt (x := q₀)
    have hrho_cd := (contDiff_pSystemNonlinearRhoL a E).contDiffAt (x := q₀)
    have hnum : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦
        Real.sqrt a * (q.1.1 1 - q.2.1 1 - E) - (q.2.2 1 - q.1.2 1) -
          E * (2 * q.2.1 1 + E) / pSystemNonlinearRhoL a E q) q₀ :=
      (((contDiffAt_const.mul ((h11.sub h21).sub contDiffAt_const)).sub
        (h22.sub h12)).sub
        ((contDiffAt_const.mul ((contDiffAt_const.mul h21).add contDiffAt_const)).div
          hrho_cd hrhoL))
    have hden_cd : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦
        2 * (1 + E / (Real.sqrt a * pSystemNonlinearRhoL a E q))) q₀ :=
      contDiffAt_const.mul (contDiffAt_const.add
        (contDiffAt_const.div (contDiffAt_const.mul hrho_cd) hsrho_ne))
    exact hnum.div hden_cd hden2_ne

private theorem contDiffAt_pSystemNonlinearSigmaMinus {a : ℝ} (ha : 0 < a)
    (E : ℝ) {q₀ : StatePair 2}
    (hrhoL : pSystemNonlinearRhoL a E q₀ ≠ 0)
    (hden : Real.sqrt a * pSystemNonlinearRhoL a E q₀ + E ≠ 0) :
    ContDiffAt ℝ 1 (pSystemNonlinearSigmaMinus a E) q₀ := by
  have hsp := contDiffAt_pSystemNonlinearSigmaPlus ha E hrhoL hden
  have hsp_0 : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦ pSystemNonlinearSigmaPlus a E q 0) q₀ :=
    (lpCoordCLM 2 0).contDiff.contDiffAt.comp q₀ hsp
  have hsp_1 : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦ pSystemNonlinearSigmaPlus a E q 1) q₀ :=
    (lpCoordCLM 2 1).contDiff.contDiffAt.comp q₀ hsp
  have h11_0 := (contDiff_sp11 0).contDiffAt (x := q₀)
  have h11_1 := (contDiff_sp11 1).contDiffAt (x := q₀)
  have h21_0 := (contDiff_sp21 0).contDiffAt (x := q₀)
  have h21_1 := (contDiff_sp21 1).contDiffAt (x := q₀)
  refine contDiffAt_euclidean2 ?_ ?_ <;>
    · simp only [pSystemNonlinearSigmaMinus, PiLp.sub_apply, mulDiagVec_apply]
      fun_prop

/-- **Smoothness (`ContDiffAt ℝ 1`) of the nonlinear Approach 4 Riemann solver**:
whenever $a > 0$, $\rho_L(q_0) \neq 0$, and $\sqrt{a}\,\rho_L(q_0) + \mathcal{E} \neq 0$,
`pSystemNonlinearRiemannSolver a E` is $C^1$ at $q_0$. -/
theorem contDiffAt_pSystemNonlinearRiemannSolver {a : ℝ} (ha : 0 < a)
    (E : ℝ) {q₀ : StatePair 2}
    (hrhoL : pSystemNonlinearRhoL a E q₀ ≠ 0)
    (hden : Real.sqrt a * pSystemNonlinearRhoL a E q₀ + E ≠ 0) :
    ContDiffAt ℝ 1 (pSystemNonlinearRiemannSolver a E) q₀ := by
  have hsm := contDiffAt_pSystemNonlinearSigmaMinus ha E hrhoL hden
  have hsp := contDiffAt_pSystemNonlinearSigmaPlus ha E hrhoL hden
  have hsm_0 : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦ pSystemNonlinearSigmaMinus a E q 0) q₀ :=
    (lpCoordCLM 2 0).contDiff.contDiffAt.comp q₀ hsm
  have hsm_1 : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦ pSystemNonlinearSigmaMinus a E q 1) q₀ :=
    (lpCoordCLM 2 1).contDiff.contDiffAt.comp q₀ hsm
  have hsp_0 : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦ pSystemNonlinearSigmaPlus a E q 0) q₀ :=
    (lpCoordCLM 2 0).contDiff.contDiffAt.comp q₀ hsp
  have hsp_1 : ContDiffAt ℝ 1 (fun q : StatePair 2 ↦ pSystemNonlinearSigmaPlus a E q 1) q₀ :=
    (lpCoordCLM 2 1).contDiff.contDiffAt.comp q₀ hsp
  have h11_0 := (contDiff_sp11 0).contDiffAt (x := q₀)
  have h11_1 := (contDiff_sp11 1).contDiffAt (x := q₀)
  have h12_0 := (contDiff_sp12 0).contDiffAt (x := q₀)
  have h12_1 := (contDiff_sp12 1).contDiffAt (x := q₀)
  have h21_0 := (contDiff_sp21 0).contDiffAt (x := q₀)
  have h21_1 := (contDiff_sp21 1).contDiffAt (x := q₀)
  have h22_0 := (contDiff_sp22 0).contDiffAt (x := q₀)
  have h22_1 := (contDiff_sp22 1).contDiffAt (x := q₀)
  refine contDiffAt_statePair2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [pSystemNonlinearRiemannSolver, laxStatePair_def, laxStateMinus_def,
        laxStatePlus_def, PiLp.sub_apply, PiLp.add_apply, mulDiagVec_apply]
      fun_prop

/-- Smoothness (`ContDiffOn ℝ 1`) of `pSystemNonlinearRiemannSolver a E` on the regular
non-vacuum / non-sonic locus $\{q \mid \rho_L(q) \neq 0 \wedge \sqrt{a}\,\rho_L(q) + \mathcal{E}
\neq 0\}$ for $a > 0$. -/
theorem contDiffOn_pSystemNonlinearRiemannSolver {a : ℝ} (ha : 0 < a) (E : ℝ) :
    ContDiffOn ℝ 1 (pSystemNonlinearRiemannSolver a E)
      {q : StatePair 2 | pSystemNonlinearRhoL a E q ≠ 0 ∧
        Real.sqrt a * pSystemNonlinearRhoL a E q + E ≠ 0} :=
  fun _ hq ↦ (contDiffAt_pSystemNonlinearRiemannSolver ha E hq.1 hq.2).contDiffWithinAt

/-- **Limit Riemann solver regularity for nonlinear Approach 4**:
for $a > 0$, $\rho_L(q_0) \neq 0$, and $\sqrt{a}\,\rho_L(q_0) + \mathcal{E} \neq 0$,
whenever $Q_0(\varepsilon) = q_0 + \mathcal{O}(\varepsilon)$ as $\varepsilon \to 0^+$,
the nonlinear Approach 4 Riemann solver satisfies
$\mathcal{RS}(Q_0(\varepsilon)) = \mathcal{RS}(q_0) + \mathcal{O}(\varepsilon)$ and the limit
state `sol = RS(q₀)` satisfies `pSystemNonlinearCoupling E sol.1 sol.2 = 0`. -/
theorem pSystemNonlinearRiemannSolver_isBigO {a : ℝ} (ha : 0 < a)
    (E : ℝ) {q₀ : StatePair 2}
    (hrhoL : pSystemNonlinearRhoL a E q₀ ≠ 0)
    (hden : Real.sqrt a * pSystemNonlinearRhoL a E q₀ + E ≠ 0)
    (Qₜ : ℝ → StatePair 2)
    (hexp : (fun eps ↦ Qₜ eps - q₀) =O[𝓝[>] (0 : ℝ)] id) :
    let sol := pSystemNonlinearRiemannSolver a E q₀
    (fun eps ↦ pSystemNonlinearRiemannSolver a E (Qₜ eps) - sol)
      =O[𝓝[>] (0 : ℝ)] id ∧
      pSystemNonlinearCoupling E sol.1 sol.2 = 0 :=
  ⟨isBigO_sub_of_differentiableAt
    ((contDiffAt_pSystemNonlinearRiemannSolver ha E hrhoL hden).differentiableAt one_ne_zero)
    hexp,
    (pSystemNonlinearRiemannSolver_isHalfRiemannSolution ha q₀ hrhoL hden).2⟩

/-! ### 5.3 Numerical Experiment Quantities and Non-Vacuity Witness -/

/-- Time-dependent gas-turbine momentum outtake $\mathcal{E}(t)$:
$-\mathcal{E}(t) = \min\{0.6 t, 3 t\}$ for $0 \le t < 0.3$ and
$-\mathcal{E}(t) = \max\{0, -3 t + 1.5\}$ for $t \ge 0.3$. -/
noncomputable def turbineMomentumOuttake (t : ℝ) : ℝ :=
  -(if t < 0.3 then min (0.6 * t) (3 * t) else max 0 (-3 * t + 1.5))

/-- At $t = 0$, $t = 0.3$, and $t \ge 0.5$, the momentum outtake evaluates to
$0$, $-0.6$, and $0$ respectively. -/
theorem turbineMomentumOuttake_values :
    turbineMomentumOuttake 0 = 0 ∧
      turbineMomentumOuttake 0.3 = -0.6 ∧
      ∀ t : ℝ, 0.5 ≤ t → turbineMomentumOuttake t = 0 := by
  refine ⟨by unfold turbineMomentumOuttake; norm_num, ?_, ?_⟩
  · unfold turbineMomentumOuttake
    split_ifs <;> [linarith; norm_num]
  · intro t ht
    rw [turbineMomentumOuttake, ite_eq_right (by linarith), max_eq_left (by linarith), neg_zero]

/-- For all $t \ge 0$, the gas-turbine momentum outtake satisfies $\mathcal{E}(t) \le 0$. -/
theorem turbineMomentumOuttake_nonpos :
    ∀ t : ℝ, 0 ≤ t → turbineMomentumOuttake t ≤ 0 := by
  intro t ht
  unfold turbineMomentumOuttake
  rw [neg_nonpos]
  split_ifs <;> [exact le_min (by linarith) (by linarith); exact le_max_left 0 _]


/-- CFL time step $\Delta t = \mathrm{CFL} \cdot \Delta x / \sqrt{a}$. -/
noncomputable def cflTimeStep (cfl dx a : ℝ) : ℝ :=
  cfl * (dx / Real.sqrt a)

/-- Momentum coupling error $E^1 = |(U_{-1})_2 - (U_0)_2 - \mathcal{E}|$
(`\eqref{eq:couplingerrors}`). -/
def couplingErrorMomentum (E : ℝ) (U : ℤ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |U (-1) 1 - U 0 1 - E|

/-- Density coupling error $E^2 = |(U_{-1})_1 - (U_0)_1|$ (`\eqref{eq:couplingerrors}`). -/
def couplingErrorDensity (U : ℤ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |U (-1) 0 - U 0 0|

/-- Discrete $L^1$ time-accumulated coupling error $\sum_{k=0}^{k_T} \Delta t\,E(t^k)$. -/
def discreteL1CouplingError (dt : ℝ) (kT : ℕ) (err : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (kT + 1), dt * err k

/-- **Joint Section 5 positive-density non-vacuity witness**:
instantiates the numerical test-case parameters ($\alpha = 146820.4$, $\gamma = 1$,
$\mathcal{E} = -0.6$, $a = 150000$) and uniform equilibrium state $Q_0$ with $\rho = 1, m = 1$,
verifying jointly:
1. positivity of $\rho_L(Q_0)$ and $\sqrt{a}\,\rho_L(Q_0) + \mathcal{E}$;
2. half-Riemann solvability and uniqueness for `pSystemNonlinearRiemannSolver a E Q₀`;
3. consistency of Approach 4 on all positive-density states; and
4. inconsistency of Approaches 1–3 on positive-density states. -/
theorem pSystem_nonvacuity_witness :
    let alpha : ℝ := 146820.4
    let gamma : ℝ := 1
    let E : ℝ := -0.6
    let a : ℝ := 150000
    let U₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let V₀ : EuclideanSpace ℝ (Fin 2) := pSystemFlux alpha gamma U₀
    let Q₀ : StatePair 2 := ((U₀, V₀), (U₀, V₀))
    let sol := pSystemNonlinearRiemannSolver a E Q₀
    0 < alpha ∧ 0 < gamma ∧ E ≤ 0 ∧ 0 < a ∧
      0 < pSystemNonlinearRhoL a E Q₀ ∧
      0 < Real.sqrt a * pSystemNonlinearRhoL a E Q₀ + E ∧
      IsHalfRiemannSolution (pSystemSpeed a) (pSystemSpeed a)
        (fun QR QL ↦ prodToVec (pSystemNonlinearCoupling E QR QL))
        Q₀.1 Q₀.2 sol.1 sol.2 ∧
      pSystemNonlinearCoupling E sol.1 sol.2 = 0 ∧
      (∀ QR QL : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        IsHalfRiemannSolution (pSystemSpeed a) (pSystemSpeed a)
          (fun QR' QL' ↦ prodToVec (pSystemNonlinearCoupling E QR' QL'))
          Q₀.1 Q₀.2 QR QL →
        pSystemNonlinearCoupling E QR QL = 0 →
        (QR, QL) = sol) ∧
      (∀ UR UL : EuclideanSpace ℝ (Fin 2), 0 < UR 0 → 0 < UL 0 →
        (pSystemOriginalCoupling alpha gamma E UR UL = 0 ↔
          pSystemNonlinearCoupling E
            (UR, pSystemFlux alpha gamma UR) (UL, pSystemFlux alpha gamma UL) = 0)) ∧
      (∀ beta1 beta2 : ℝ,
        (beta1, beta2) ∈ ({(1, 0), (0, 1), (1, 1)} : Set (ℝ × ℝ)) →
        ¬ (∀ UR UL : EuclideanSpace ℝ (Fin 2), 0 < UR 0 → 0 < UL 0 →
          (pSystemOriginalCoupling alpha gamma E UR UL = 0 ↔
            pSystemLinearCoupling beta1 beta2 E
              (UR, pSystemFlux alpha gamma UR) (UL, pSystemFlux alpha gamma UL) = 0))) := by
  dsimp only
  have halpha : (0 : ℝ) < 146820.4 := by norm_num
  have hgamma : (0 : ℝ) < 1 := by norm_num
  have ha : (0 : ℝ) < 150000 := by norm_num
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 150000 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_ne : Real.sqrt 150000 ≠ 0 := (zero_lt_one.trans hsqrt_gt).ne'
  let U₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let Q₀ : StatePair 2 := ((U₀, pSystemFlux 146820.4 1 U₀), (U₀, pSystemFlux 146820.4 1 U₀))
  have hrho_eq : pSystemNonlinearRhoL 150000 (-0.6) Q₀ = 1 + 0.3 / Real.sqrt 150000 := by
    simp only [pSystemNonlinearRhoL, Q₀, U₀, pSystemFlux_apply_zero, Matrix.cons_val_zero]
    field_simp [hsqrt_ne]; ring
  have hrho_pos : 0 < pSystemNonlinearRhoL 150000 (-0.6) Q₀ := by rw [hrho_eq]; positivity
  have hden_pos : 0 < Real.sqrt 150000 * pSystemNonlinearRhoL 150000 (-0.6) Q₀ + (-0.6) := by
    have hden_eq :
        Real.sqrt 150000 * pSystemNonlinearRhoL 150000 (-0.6) Q₀ + (-0.6) =
          Real.sqrt 150000 - 0.3 := by rw [hrho_eq]; field_simp [hsqrt_ne]; ring
    linarith
  obtain ⟨hhr, hcpl⟩ :=
    pSystemNonlinearRiemannSolver_isHalfRiemannSolution ha Q₀ hrho_pos.ne' hden_pos.ne'
  exact ⟨halpha, hgamma, by norm_num, ha, hrho_pos, hden_pos, hhr, hcpl,
    fun QR QL hhr' hcpl' ↦
      pSystemNonlinearRiemannSolver_unique ha Q₀ QR QL hrho_pos.ne' hden_pos.ne' hhr' hcpl',
    fun UR UL hUR hUL ↦ pSystem_approach4_consistent_on_pos_density halpha hgamma hUR hUL,
    fun beta1 beta2 hbeta ↦
      pSystem_approaches123_inconsistent_on_pos_density halpha hgamma (by norm_num) hbeta⟩


end Papers.arxiv_2304_13946
