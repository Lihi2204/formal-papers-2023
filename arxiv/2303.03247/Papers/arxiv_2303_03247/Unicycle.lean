module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Example 1: Unicycle Model, Obstacle Geometry, and Moving-Obstacle Barriers

Formalization of Example 1 (, Section II-C) of Tamas G. Molnar and Aaron D.
Ames, *Safety-Critical Control with Bounded Inputs via Reduced Order Models*
(`arXiv:2303.03247v1`):

- Unicycle drift $f(x) = 0$ and input matrix $g(x)$ (`(eq:unicycle)`), coordinatewise kinematics,
  admissible input box $\mathcal{U} = [v_{\min}, v_{\max}] \times [-\omega_{\max}, \omega_{\max}]$
  and its convexity, and desired tracking controller $k_{\rm d}(x)$.
- Obstacle Euclidean distance $D = \|p - p_{\rm O}\|$, unit normal $n = (p - p_{\rm O}) / D$,
  orthogonal projection matrix $P = I - n n^\top$, heading vectors $q, r$, and exact derivatives
  $\partial D / \partial p = n^\top$ and $\partial n / \partial p = P / D$.
- Safety barrier $h(x, t) = D - R_{\rm O} + \delta n^\top q$ and backup barrier
  $h_{\rm b}(x, t) = n^\top (q v_{\max} - \dot{p}_{\rm O})$ together with their exact spatial and
  temporal derivatives, smooth backup controller $k_{\rm b}(x, t)$ admissibility in $\mathcal{U}$,
  and sinusoidal moving-obstacle trajectory $p_{\rm O}(t)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_03247.unicycleDrift`,
  `Papers.arxiv_2303_03247.unicycleInputMatrix`,
  `Papers.arxiv_2303_03247.unicycleRhs_coords`: unicycle control-affine dynamics.
- `Papers.arxiv_2303_03247.unicycleInputSet`,
  `Papers.arxiv_2303_03247.convex_unicycleInputSet`: admissible input box and its convexity.
- `Papers.arxiv_2303_03247.obstacleDist`, `Papers.arxiv_2303_03247.obstacleNormal`,
  `Papers.arxiv_2303_03247.obstacleProjMatrix`, `Papers.arxiv_2303_03247.headingVec`,
  `Papers.arxiv_2303_03247.headingPerpVec`,
  `Papers.arxiv_2303_03247.hasFDerivAt_obstacleDist`,
  `Papers.arxiv_2303_03247.hasFDerivAt_obstacleNormal`: obstacle geometry and derivatives.
- `Papers.arxiv_2303_03247.unicycleBarrier`,
  `Papers.arxiv_2303_03247.hasFDerivAt_unicycleBarrier_state`,
  `Papers.arxiv_2303_03247.hasDerivAt_unicycleBarrier_time`: safety barrier and derivatives.
- `Papers.arxiv_2303_03247.unicycleBackupController`,
  `Papers.arxiv_2303_03247.unicycleBackupController_mem_inputSet`,
  `Papers.arxiv_2303_03247.unicycleBackupBarrier`,
  `Papers.arxiv_2303_03247.hasFDerivAt_unicycleBackupBarrier_state`,
  `Papers.arxiv_2303_03247.hasDerivAt_unicycleBackupBarrier_time`,
  `Papers.arxiv_2303_03247.unicycleBarrier_lieDeriv_stationary`,
  `Papers.arxiv_2303_03247.unicycleBackupBarrier_lieDeriv_stationary`,
  `Papers.arxiv_2303_03247.unicycleBackupBarrier_lieDeriv_stationary_nonneg`,
  `Papers.arxiv_2303_03247.unicycle_stationary_backupSet_subtangential`:
  backup controller, backup barrier, stationary-obstacle Lie derivative identities, and
  subtangentiality on the joint backup set $\{h \ge 0\} \cap \{h_{\rm b} \ge 0\}$.
- `Papers.arxiv_2303_03247.sinusoidalObstaclePos`,
  `Papers.arxiv_2303_03247.hasDerivAt_sinusoidalObstaclePos`,
  `Papers.arxiv_2303_03247.hasDerivAt_sinusoidalObstacleVel`: sinusoidal moving obstacle.

## Source correspondence

- `2022_acc.tex` (`arXiv:2303.03247v1`), Section II-C, Example 1
  (, lines 548–653): eq. `(eq:unicycle)` and unlabeled equations (21)–(28) for
  $k_{\rm d}$, $D$, $n$, $P$, $q$, $r$, $h$, $\nabla h$, $\partial h/\partial t$, $k_{\rm b}$,
  $h_{\rm b}$, $\nabla h_{\rm b}$, $\partial h_{\rm b}/\partial t$, Lie derivatives and
  joint-backup-set subtangentiality along $k_{\rm b}$ for a stationary obstacle ($\delta = 0$,
  `unicycle_stationary_backupSet_subtangential`, lines 640–644), and $p_{\rm O}(t)$.

## Formalization notes

None in Example 1; see `Papers/arxiv_2303_03247/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2303_03247

section UnicycleExample

/-- Zero drift vector field $f(x) = 0$ of the unicycle model. -/
def unicycleDrift : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ 0

theorem unicycleDrift_def :
    unicycleDrift = fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : EuclideanSpace ℝ (Fin 3)) :=
  rfl

@[simp]
theorem unicycleDrift_apply (x : EuclideanSpace ℝ (Fin 3)) : unicycleDrift x = 0 :=
  rfl

/-- Input matrix $g(x) = \begin{bmatrix} \cos\psi & 0 \\ \sin\psi & 0 \\ 0 & 1 \end{bmatrix}$
of the unicycle model with state $x = (\xi, \eta, \psi)$. -/
def unicycleInputMatrix (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos (x 2)
    | 1, 0 => Real.sin (x 2)
    | 2, 1 => 1
    | _, _ => 0

theorem unicycleInputMatrix_def (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleInputMatrix x =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => Real.cos (x 2)
        | 1, 0 => Real.sin (x 2)
        | 2, 1 => 1
        | _, _ => 0 :=
  rfl

@[simp]
theorem unicycleInputMatrix_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (j : Fin 2) :
    unicycleInputMatrix x i j =
      match i, j with
      | 0, 0 => Real.cos (x 2)
      | 1, 0 => Real.sin (x 2)
      | 2, 1 => 1
      | _, _ => 0 :=
  rfl

/-- Componentwise evaluation of the unicycle control-affine dynamics
$\dot{\xi} = v \cos\psi$, $\dot{\eta} = v \sin\psi$, $\dot{\psi} = \omega$. -/
theorem unicycleRhs_coords (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 2)) :
    controlAffineRhs unicycleDrift unicycleInputMatrix x u 0 = u 0 * Real.cos (x 2) ∧
    controlAffineRhs unicycleDrift unicycleInputMatrix x u 1 = u 0 * Real.sin (x 2) ∧
    controlAffineRhs unicycleDrift unicycleInputMatrix x u 2 = u 1 := by
  simp [unicycleDrift, unicycleInputMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Admissible input box
$\mathcal{U} = [v_{\min}, v_{\max}] \times [-\omega_{\max}, \omega_{\max}]$
for the unicycle model. -/
def unicycleInputSet (v_min v_max ω_max : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Set.Icc v_min v_max ∧ u 1 ∈ Set.Icc (-ω_max) ω_max}

theorem unicycleInputSet_def (v_min v_max ω_max : ℝ) :
    unicycleInputSet v_min v_max ω_max =
      {u | u 0 ∈ Set.Icc v_min v_max ∧ u 1 ∈ Set.Icc (-ω_max) ω_max} :=
  rfl

@[simp]
theorem mem_unicycleInputSet_iff {v_min v_max ω_max : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ unicycleInputSet v_min v_max ω_max ↔
      u 0 ∈ Set.Icc v_min v_max ∧ u 1 ∈ Set.Icc (-ω_max) ω_max :=
  Iff.rfl

/-- The admissible unicycle input box $\mathcal{U}$ is convex. -/
theorem convex_unicycleInputSet (v_min v_max ω_max : ℝ) :
    Convex ℝ (unicycleInputSet v_min v_max ω_max) := by
  have h0 : Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Set.Icc v_min v_max} :=
    (convex_Icc v_min v_max).linear_preimage ((EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
  have h1 : Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | u 1 ∈ Set.Icc (-ω_max) ω_max} :=
    (convex_Icc (-ω_max) ω_max).linear_preimage ((EuclideanSpace.proj (1 : Fin 2)).toLinearMap)
  exact h0.inter h1

/-- Desired tracking controller $k_{\rm d}(x) = [v_{\rm g}, K_\eta (\eta_{\rm g} - \eta) -
K_\psi \sin\psi]^\top$ for the unicycle model. -/
def unicycleDesiredController (v_g K_η η_g K_ψ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v_g, K_η * (η_g - x 1) - K_ψ * Real.sin (x 2)]

theorem unicycleDesiredController_def (v_g K_η η_g K_ψ : ℝ) :
    unicycleDesiredController v_g K_η η_g K_ψ =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        WithLp.toLp 2 ![v_g, K_η * (η_g - x 1) - K_ψ * Real.sin (x 2)] :=
  rfl

@[simp]
theorem unicycleDesiredController_apply (v_g K_η η_g K_ψ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    unicycleDesiredController v_g K_η η_g K_ψ x =
      WithLp.toLp 2 ![v_g, K_η * (η_g - x 1) - K_ψ * Real.sin (x 2)] :=
  rfl

/-- Planar position $p = (\xi, \eta) \in \mathbb{R}^2$ extracted from the unicycle state
$x = (\xi, \eta, \psi) \in \mathbb{R}^3$. -/
def planarPos (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

theorem planarPos_def :
    planarPos = fun x : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![x 0, x 1] :=
  rfl

@[simp]
theorem planarPos_apply (x : EuclideanSpace ℝ (Fin 3)) :
    planarPos x = WithLp.toLp 2 ![x 0, x 1] :=
  rfl

/-- Euclidean distance $D = \|p - p_{\rm O}\|$ from the obstacle center. -/
def obstacleDist (p p_O : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p - p_O‖

theorem obstacleDist_def (p p_O : EuclideanSpace ℝ (Fin 2)) :
    obstacleDist p p_O = ‖p - p_O‖ :=
  rfl

@[simp]
theorem obstacleDist_apply (p p_O : EuclideanSpace ℝ (Fin 2)) :
    obstacleDist p p_O = ‖p - p_O‖ :=
  rfl

/-- Unit normal vector $n = (p - p_{\rm O}) / \|p - p_{\rm O}\|$ pointing away from the
obstacle center. -/
def obstacleNormal (p p_O : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖p - p_O‖)⁻¹ • (p - p_O)

theorem obstacleNormal_def (p p_O : EuclideanSpace ℝ (Fin 2)) :
    obstacleNormal p p_O = (‖p - p_O‖)⁻¹ • (p - p_O) :=
  rfl

@[simp]
theorem obstacleNormal_apply (p p_O : EuclideanSpace ℝ (Fin 2)) :
    obstacleNormal p p_O = (‖p - p_O‖)⁻¹ • (p - p_O) :=
  rfl

/-- Orthogonal projection matrix $P = I - n n^\top$ onto the hyperplane normal to $n$. -/
def obstacleProjMatrix (p p_O : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - Matrix.vecMulVec (obstacleNormal p p_O).ofLp (obstacleNormal p p_O).ofLp

theorem obstacleProjMatrix_def (p p_O : EuclideanSpace ℝ (Fin 2)) :
    obstacleProjMatrix p p_O =
      1 - Matrix.vecMulVec (obstacleNormal p p_O).ofLp (obstacleNormal p p_O).ofLp :=
  rfl

@[simp]
theorem obstacleProjMatrix_apply (p p_O : EuclideanSpace ℝ (Fin 2)) :
    obstacleProjMatrix p p_O =
      1 - Matrix.vecMulVec (obstacleNormal p p_O).ofLp (obstacleNormal p p_O).ofLp :=
  rfl

/-- Unit heading vector $q = (\cos\psi, \sin\psi)^\top$. -/
def headingVec (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]

theorem headingVec_def :
    headingVec = fun ψ : ℝ ↦ WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ] :=
  rfl

@[simp]
theorem headingVec_apply (ψ : ℝ) :
    headingVec ψ = WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ] :=
  rfl

/-- Unit vector $r = (-\sin\psi, \cos\psi)^\top$ perpendicular to the heading direction. -/
def headingPerpVec (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ]

theorem headingPerpVec_def :
    headingPerpVec = fun ψ : ℝ ↦ WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ] :=
  rfl

@[simp]
theorem headingPerpVec_apply (ψ : ℝ) :
    headingPerpVec ψ = WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ] :=
  rfl

private lemma hasFDerivAt_euclideanNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (InnerProductSpace.toDual ℝ E (‖x‖⁻¹ • x)) x := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := hsq.sqrt (pow_ne_zero 2 hnx)
  have hfun : (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = (fun y : E ↦ ‖y‖) := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun, Real.sqrt_sq (norm_nonneg x)] at hsqrt
  convert hsqrt using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul]
  field_simp [hnx]
  ring

/-- Continuous linear map extracting planar position $(\xi, \eta) \in \mathbb{R}^2$
from the unicycle state $x = (\xi, \eta, \psi) \in \mathbb{R}^3$. -/
def planarPosCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := planarPos
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }

theorem planarPosCLM_def :
    planarPosCLM = LinearMap.toContinuousLinearMap
      { toFun := planarPos
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp } :=
  rfl

@[simp]
theorem planarPosCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    planarPosCLM x = planarPos x :=
  rfl

private def obstacleNormalFDerivCLM (p p_O : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (obstacleDist p p_O)⁻¹ •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (obstacleNormal p p_O)).smulRight
        (obstacleNormal p p_O))

private lemma obstacleNormalFDerivCLM_apply (p p_O w : EuclideanSpace ℝ (Fin 2)) :
    obstacleNormalFDerivCLM p p_O w =
      (obstacleDist p p_O)⁻¹ •
        WithLp.toLp 2 (Matrix.mulVec (obstacleProjMatrix p p_O) w.ofLp) := by
  ext i
  fin_cases i <;>
    simp only [obstacleNormalFDerivCLM, obstacleProjMatrix, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    ring

private lemma hasFDerivAt_obstacleNormal_clm {p p_O : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ p_O) :
    HasFDerivAt (fun q ↦ obstacleNormal q p_O) (obstacleNormalFDerivCLM p p_O) p := by
  have hv : p - p_O ≠ 0 := sub_ne_zero.mpr hp
  have hD : ‖p - p_O‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : HasFDerivAt (fun q ↦ ‖q - p_O‖)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (obstacleNormal p p_O)) p :=
    ((hasFDerivAt_euclideanNorm hv).comp p ((hasFDerivAt_id p).sub_const p_O)).congr_fderiv
      (by simp [obstacleNormal])
  have hinv : HasFDerivAt (fun q ↦ (‖q - p_O‖)⁻¹)
      ((-1 / ‖p - p_O‖ ^ 2) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (obstacleNormal p p_O)) p :=
    ((hasDerivAt_id ‖p - p_O‖).inv hD).comp_hasFDerivAt p hnorm
  have hsub : HasFDerivAt (fun q ↦ q - p_O)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p :=
    (hasFDerivAt_id p).sub_const p_O
  refine (hinv.smul hsub).congr_fderiv ?_
  ext w i
  simp only [obstacleNormalFDerivCLM, obstacleNormal, obstacleDist, add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    InnerProductSpace.toDual_apply_apply, smul_sub, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Gradient identity $\partial D / \partial p = n^\top$ for the obstacle distance
$D(p) = \|p - p_{\rm O}\|$ at $p \ne p_{\rm O}$. -/
theorem hasFDerivAt_obstacleDist {p p_O : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ p_O) :
    HasFDerivAt (fun p ↦ obstacleDist p p_O)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (obstacleNormal p p_O)) p := by
  have hv : p - p_O ≠ 0 := sub_ne_zero.mpr hp
  exact ((hasFDerivAt_euclideanNorm hv).comp p ((hasFDerivAt_id p).sub_const p_O)).congr_fderiv
    (by simp)

/-- Derivative identity $\partial n / \partial p = P / D$ for the unit normal vector
$n(p) = (p - p_{\rm O}) / \|p - p_{\rm O}\|$ at $p \ne p_{\rm O}$. -/
theorem hasFDerivAt_obstacleNormal {p p_O : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ p_O)
    (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun p ↦ obstacleNormal p p_O) p w =
      (obstacleDist p p_O)⁻¹ •
        WithLp.toLp 2 (Matrix.mulVec (obstacleProjMatrix p p_O) w.ofLp) := by
  rw [(hasFDerivAt_obstacleNormal_clm hp).fderiv, obstacleNormalFDerivCLM_apply]

private lemma norm_piLp2_le_abs_sum (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_abs (v.ofLp 0), sq_abs (v.ofLp 1),
      abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma hasDerivAt_piLp2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t := by
  rw [hasDerivAt_iff_tendsto_slope] at h₀ h₁ ⊢
  rw [Metric.tendsto_nhds] at h₀ h₁ ⊢
  intro ε hε
  filter_upwards [h₀ (ε / 2) (half_pos hε), h₁ (ε / 2) (half_pos hε)] with s hs0 hs1
  rw [dist_eq_norm, Real.norm_eq_abs] at hs0 hs1
  rw [dist_eq_norm]
  have hnorm := norm_piLp2_le_abs_sum
    (slope (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) t s - WithLp.toLp 2 ![d₀, d₁])
  have hcomp :
      |(slope (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) t s - WithLp.toLp 2 ![d₀, d₁]) 0| +
        |(slope (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) t s - WithLp.toLp 2 ![d₀, d₁]) 1| =
        |slope f₀ t s - d₀| + |slope f₁ t s - d₁| := by
    simp only [slope_def_field, slope_def_module]
    simp [div_eq_inv_mul]
  linarith

private lemma hasDerivAt_headingVec (ψ : ℝ) :
    HasDerivAt headingVec (headingPerpVec ψ) ψ :=
  (hasDerivAt_piLp2 (Real.hasDerivAt_cos ψ) (Real.hasDerivAt_sin ψ)).congr_deriv rfl

private lemma inner_projMatrix_symm (p p_O u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, WithLp.toLp 2 (Matrix.mulVec (obstacleProjMatrix p p_O) v.ofLp)⟫_ℝ =
      ⟪WithLp.toLp 2 (Matrix.mulVec (obstacleProjMatrix p p_O) u.ofLp), v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    obstacleProjMatrix, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, dotProduct, zero_ne_one, one_ne_zero, ↓reduceIte]
  ring

/-- Time-varying safety barrier function $h(x, t) = D - R_{\rm O} + \delta n^\top q$
for the unicycle obstacle avoidance task. -/
def unicycleBarrier (R_O δ : ℝ) (p_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  obstacleDist (planarPos x) (p_O t) - R_O +
    δ * ⟪obstacleNormal (planarPos x) (p_O t), headingVec (x 2)⟫_ℝ

theorem unicycleBarrier_def (R_O δ : ℝ) (p_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBarrier R_O δ p_O x t =
      obstacleDist (planarPos x) (p_O t) - R_O +
        δ * ⟪obstacleNormal (planarPos x) (p_O t), headingVec (x 2)⟫_ℝ :=
  rfl

@[simp]
theorem unicycleBarrier_apply (R_O δ : ℝ) (p_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBarrier R_O δ p_O x t =
      obstacleDist (planarPos x) (p_O t) - R_O +
        δ * ⟪obstacleNormal (planarPos x) (p_O t), headingVec (x 2)⟫_ℝ :=
  rfl

/-- Spatial derivative $\nabla_x h(x, t) = [n^\top + \delta q^\top P / D,\ \delta n^\top r]$
of the unicycle barrier function. -/
theorem hasFDerivAt_unicycleBarrier_state {R_O δ : ℝ}
    {p_O : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O t) :
    HasFDerivAt (fun x ↦ unicycleBarrier R_O δ p_O x t)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (obstacleNormal (planarPos x) (p_O t) +
            (δ * (obstacleDist (planarPos x) (p_O t))⁻¹) •
              WithLp.toLp 2
                (Matrix.mulVec (obstacleProjMatrix (planarPos x) (p_O t))
                  (headingVec (x 2)).ofLp))).comp planarPosCLM +
        (δ * ⟪obstacleNormal (planarPos x) (p_O t), headingPerpVec (x 2)⟫_ℝ) •
          (EuclideanSpace.proj (2 : Fin 3))) x := by
  have hD : HasFDerivAt (fun y ↦ obstacleDist (planarPos y) (p_O t))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (obstacleNormal (planarPos x) (p_O t))).comp planarPosCLM) x :=
    (hasFDerivAt_obstacleDist hp).comp x planarPosCLM.hasFDerivAt
  have hn : HasFDerivAt (fun y ↦ obstacleNormal (planarPos y) (p_O t))
      ((obstacleNormalFDerivCLM (planarPos x) (p_O t)).comp planarPosCLM) x :=
    (hasFDerivAt_obstacleNormal_clm hp).comp x planarPosCLM.hasFDerivAt
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ headingVec (y 2))
      (p2.smulRight (headingPerpVec (x 2))) x := by
    refine ((hasDerivAt_headingVec (p2 x)).hasFDerivAt.comp x p2.hasFDerivAt).congr_fderiv ?_
    ext dx
    simp [p2]
  have hinner := hn.inner ℝ hq
  refine ((hD.sub_const R_O).add (hinner.const_mul δ)).congr_fderiv ?_
  ext dx
  simp only [p2, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    planarPosCLM_apply, obstacleNormalFDerivCLM_apply, inner_add_left, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm (headingVec (x 2)),
    inner_projMatrix_symm (planarPos x) (p_O t) (headingVec (x 2)) (planarPos dx)]
  ring

/-- Time derivative $\partial h / \partial t(x, t) = -n^\top \dot{p}_{\rm O} - \delta q^\top P
\dot{p}_{\rm O} / D$ of the unicycle barrier function. -/
theorem hasDerivAt_unicycleBarrier_time {R_O δ : ℝ}
    {p_O : ℝ → EuclideanSpace ℝ (Fin 2)} {pDot_O : EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O t) (hpO : HasDerivAt p_O pDot_O t) :
    HasDerivAt (fun s ↦ unicycleBarrier R_O δ p_O x s)
      (-⟪obstacleNormal (planarPos x) (p_O t), pDot_O⟫_ℝ -
        δ * (obstacleDist (planarPos x) (p_O t))⁻¹ *
          ⟪headingVec (x 2),
            WithLp.toLp 2
              (Matrix.mulVec (obstacleProjMatrix (planarPos x) (p_O t)) pDot_O.ofLp)⟫_ℝ) t := by
  have hv : planarPos x - p_O t ≠ 0 := sub_ne_zero.mpr hp
  have hsub : HasDerivAt (fun s ↦ planarPos x - p_O s) (-pDot_O) t :=
    hpO.const_sub (planarPos x)
  have hD : HasDerivAt (fun s ↦ obstacleDist (planarPos x) (p_O s))
      (-⟪obstacleNormal (planarPos x) (p_O t), pDot_O⟫_ℝ) t := by
    refine ((hasFDerivAt_euclideanNorm hv).comp_hasDerivAt t hsub).congr_deriv ?_
    simp [obstacleNormal, InnerProductSpace.toDual_apply_apply, inner_neg_right, inner_smul_left,
      inner_sub_left]
    ring
  have hn : HasDerivAt (fun s ↦ obstacleNormal (planarPos x) (p_O s))
      (-(obstacleDist (planarPos x) (p_O t))⁻¹ •
        WithLp.toLp 2
          (Matrix.mulVec (obstacleProjMatrix (planarPos x) (p_O t)) pDot_O.ofLp)) t := by
    have hshift : (fun s ↦ obstacleNormal (planarPos x) (p_O s)) =
        (fun s ↦ obstacleNormal (planarPos x + (p_O t - p_O s)) (p_O t)) := by
      ext s
      simp [obstacleNormal, sub_add_sub_cancel, add_sub_right_comm]
    rw [hshift]
    have hp' : planarPos x + (p_O t - p_O t) ≠ p_O t := by simpa using hp
    have hcomp := (hasFDerivAt_obstacleNormal_clm hp').comp_hasDerivAt t
      ((hpO.const_sub (p_O t)).const_add (planarPos x))
    refine hcomp.congr_deriv ?_
    simp [obstacleNormalFDerivCLM_apply, Matrix.mulVec_neg, WithLp.toLp_neg, smul_neg]
  have hinner := hn.inner ℝ (hasDerivAt_const t (headingVec (x 2)))
  refine ((hD.sub_const R_O).add (hinner.const_mul δ)).congr_deriv ?_
  simp only [inner_zero_right, zero_add, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [real_inner_comm (headingVec (x 2))]
  ring

/-- Smooth backup controller $k_{\rm b}(x, t) = [v_{\max},\ \omega_{\max} \tanh(n^\top r /
\varepsilon)]^\top$ turning away from the obstacle at maximum speed. -/
def unicycleBackupController (v_max ω_max ε : ℝ) (p_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![v_max,
      ω_max * Real.tanh (⟪obstacleNormal (planarPos x) (p_O t), headingPerpVec (x 2)⟫_ℝ / ε)]

theorem unicycleBackupController_def (v_max ω_max ε : ℝ) (p_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBackupController v_max ω_max ε p_O x t =
      WithLp.toLp 2
        ![v_max,
          ω_max *
            Real.tanh (⟪obstacleNormal (planarPos x) (p_O t), headingPerpVec (x 2)⟫_ℝ / ε)] :=
  rfl

@[simp]
theorem unicycleBackupController_apply (v_max ω_max ε : ℝ) (p_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBackupController v_max ω_max ε p_O x t =
      WithLp.toLp 2
        ![v_max,
          ω_max *
            Real.tanh (⟪obstacleNormal (planarPos x) (p_O t), headingPerpVec (x 2)⟫_ℝ / ε)] :=
  rfl

private lemma abs_tanh_le_one (y : ℝ) : |Real.tanh y| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
    div_le_one (Real.cosh_pos y)]
  have h1 : Real.sinh y ≤ Real.cosh y := (Real.sinh_lt_cosh y).le
  have h2 : -Real.cosh y ≤ Real.sinh y := by
    have := Real.sinh_lt_cosh (-y)
    rw [Real.sinh_neg, Real.cosh_neg] at this
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- The backup controller $k_{\rm b}(x, t)$ always satisfies the input bounds
$\mathcal{U} = [v_{\min}, v_{\max}] \times [-\omega_{\max}, \omega_{\max}]$
whenever $v_{\min} \le v_{\max}$ and $\omega_{\max} \ge 0$. -/
theorem unicycleBackupController_mem_inputSet {v_min v_max ω_max ε : ℝ}
    (hv : v_min ≤ v_max) (hω : 0 ≤ ω_max)
    (p_O : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBackupController v_max ω_max ε p_O x t ∈ unicycleInputSet v_min v_max ω_max := by
  refine ⟨⟨hv, le_rfl⟩, ?_⟩
  simp only [unicycleBackupController, WithLp.ofLp_toLp, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_Icc]
  have ht := abs_le.mp (abs_tanh_le_one
    (⟪obstacleNormal (planarPos x) (p_O t), headingPerpVec (x 2)⟫_ℝ / ε))
  constructor <;> nlinarith

/-- Backup safety function $h_{\rm b}(x, t) = n^\top (q v_{\max} - \dot{p}_{\rm O})$
associated with the unicycle backup controller. -/
def unicycleBackupBarrier (v_max : ℝ) (p_O pDot_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ⟪obstacleNormal (planarPos x) (p_O t), v_max • headingVec (x 2) - pDot_O t⟫_ℝ

theorem unicycleBackupBarrier_def (v_max : ℝ) (p_O pDot_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBackupBarrier v_max p_O pDot_O x t =
      ⟪obstacleNormal (planarPos x) (p_O t), v_max • headingVec (x 2) - pDot_O t⟫_ℝ :=
  rfl

@[simp]
theorem unicycleBackupBarrier_apply (v_max : ℝ) (p_O pDot_O : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    unicycleBackupBarrier v_max p_O pDot_O x t =
      ⟪obstacleNormal (planarPos x) (p_O t), v_max • headingVec (x 2) - pDot_O t⟫_ℝ :=
  rfl

/-- Spatial derivative $\nabla_x h_{\rm b}(x, t) = [(q v_{\max} - \dot{p}_{\rm O})^\top P / D,\
n^\top r v_{\max}]$ of the unicycle backup barrier. -/
theorem hasFDerivAt_unicycleBackupBarrier_state {v_max : ℝ}
    {p_O pDot_O : ℝ → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O t) :
    HasFDerivAt (fun x ↦ unicycleBackupBarrier v_max p_O pDot_O x t)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((obstacleDist (planarPos x) (p_O t))⁻¹ •
            WithLp.toLp 2
              (Matrix.mulVec (obstacleProjMatrix (planarPos x) (p_O t))
                (v_max • headingVec (x 2) - pDot_O t).ofLp))).comp planarPosCLM +
        (⟪obstacleNormal (planarPos x) (p_O t), headingPerpVec (x 2)⟫_ℝ * v_max) •
          (EuclideanSpace.proj (2 : Fin 3))) x := by
  have hn : HasFDerivAt (fun y ↦ obstacleNormal (planarPos y) (p_O t))
      ((obstacleNormalFDerivCLM (planarPos x) (p_O t)).comp planarPosCLM) x :=
    (hasFDerivAt_obstacleNormal_clm hp).comp x planarPosCLM.hasFDerivAt
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ v_max • headingVec (y 2) - pDot_O t)
      (v_max • (p2.smulRight (headingPerpVec (x 2)))) x := by
    refine ((((hasDerivAt_headingVec (p2 x)).hasFDerivAt.comp x p2.hasFDerivAt).const_smul
      v_max).sub_const (pDot_O t)).congr_fderiv ?_
    ext dx
    simp [p2]
  refine (hn.inner ℝ hq).congr_fderiv ?_
  ext dx
  simp only [p2, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    planarPosCLM_apply, obstacleNormalFDerivCLM_apply, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [real_inner_comm (v_max • headingVec (x 2) - pDot_O t),
    inner_projMatrix_symm (planarPos x) (p_O t)
      (v_max • headingVec (x 2) - pDot_O t) (planarPos dx)]
  ring

/-- Time derivative $\partial h_{\rm b} / \partial t(x, t) =
-(q v_{\max} - \dot{p}_{\rm O})^\top P \dot{p}_{\rm O} / D - n^\top \ddot{p}_{\rm O}$
of the unicycle backup barrier. -/
theorem hasDerivAt_unicycleBackupBarrier_time {v_max : ℝ}
    {p_O pDot_O : ℝ → EuclideanSpace ℝ (Fin 2)} {pDDot_O : EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O t) (hpO : HasDerivAt p_O (pDot_O t) t)
    (hpDotO : HasDerivAt pDot_O pDDot_O t) :
    HasDerivAt (fun s ↦ unicycleBackupBarrier v_max p_O pDot_O x s)
      (-(obstacleDist (planarPos x) (p_O t))⁻¹ *
          ⟪v_max • headingVec (x 2) - pDot_O t,
            WithLp.toLp 2
              (Matrix.mulVec (obstacleProjMatrix (planarPos x) (p_O t))
                (pDot_O t).ofLp)⟫_ℝ -
        ⟪obstacleNormal (planarPos x) (p_O t), pDDot_O⟫_ℝ) t := by
  have hn : HasDerivAt (fun s ↦ obstacleNormal (planarPos x) (p_O s))
      (-(obstacleDist (planarPos x) (p_O t))⁻¹ •
        WithLp.toLp 2
          (Matrix.mulVec (obstacleProjMatrix (planarPos x) (p_O t)) (pDot_O t).ofLp)) t := by
    have hshift : (fun s ↦ obstacleNormal (planarPos x) (p_O s)) =
        (fun s ↦ obstacleNormal (planarPos x + (p_O t - p_O s)) (p_O t)) := by
      ext s
      simp [obstacleNormal, sub_add_sub_cancel, add_sub_right_comm]
    rw [hshift]
    have hp' : planarPos x + (p_O t - p_O t) ≠ p_O t := by simpa using hp
    have hcomp := (hasFDerivAt_obstacleNormal_clm hp').comp_hasDerivAt t
      ((hpO.const_sub (p_O t)).const_add (planarPos x))
    refine hcomp.congr_deriv ?_
    simp [obstacleNormalFDerivCLM_apply, Matrix.mulVec_neg, WithLp.toLp_neg, smul_neg]
  have hv : HasDerivAt (fun s ↦ v_max • headingVec (x 2) - pDot_O s) (-pDDot_O) t :=
    hpDotO.const_sub (v_max • headingVec (x 2))
  refine (hn.inner ℝ hv).congr_deriv ?_
  simp only [inner_neg_right, inner_smul_left, starRingEnd_apply, star_trivial]
  rw [real_inner_comm (v_max • headingVec (x 2) - pDot_O t)]
  ring

private lemma planarPos_controlAffineRhs_backup (v_max ω_max ε : ℝ)
    (p_O : ℝ → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    planarPos (controlAffineRhs unicycleDrift unicycleInputMatrix x
        (unicycleBackupController v_max ω_max ε p_O x t)) =
      v_max • headingVec (x 2) := by
  have h := unicycleRhs_coords x (unicycleBackupController v_max ω_max ε p_O x t)
  ext i
  fin_cases i
  · change controlAffineRhs unicycleDrift unicycleInputMatrix x _ 0 = v_max * Real.cos (x 2)
    rw [h.1]; simp [unicycleBackupController_apply]
  · change controlAffineRhs unicycleDrift unicycleInputMatrix x _ 1 = v_max * Real.sin (x 2)
    rw [h.2.1]; simp [unicycleBackupController_apply]

private lemma norm_obstacleNormal {p p_O : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ p_O) :
    ‖obstacleNormal p p_O‖ = 1 := by
  have hpos : 0 < ‖p - p_O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  simp only [obstacleNormal_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ hpos.ne'

private lemma norm_headingVec (ψ : ℝ) : ‖headingVec ψ‖ = 1 := by
  have hsq : ‖headingVec ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, headingVec_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq ψ
  nlinarith [norm_nonneg (headingVec ψ)]

private lemma inner_proj_headingVec (p p_O : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    ⟪WithLp.toLp 2 (Matrix.mulVec (obstacleProjMatrix p p_O) (headingVec ψ).ofLp),
      headingVec ψ⟫_ℝ =
      1 - ⟪obstacleNormal p p_O, headingVec ψ⟫_ℝ ^ 2 := by
  have h1 : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    obstacleProjMatrix_apply, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, dotProduct, zero_ne_one, one_ne_zero, ↓reduceIte,
    headingVec_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination h1

/-- For a stationary obstacle `p_O` and `δ = 0`, the Lie derivative of `unicycleBarrier` along
the backup controller `unicycleBackupController` equals `unicycleBackupBarrier`. -/
theorem unicycleBarrier_lieDeriv_stationary {R_O v_max ω_max ε : ℝ}
    {p_O : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O) :
    fderiv ℝ (fun y ↦ unicycleBarrier R_O 0 (fun _ ↦ p_O) y t) x
        (controlAffineRhs unicycleDrift unicycleInputMatrix x
          (unicycleBackupController v_max ω_max ε (fun _ ↦ p_O) x t)) =
      unicycleBackupBarrier v_max (fun _ ↦ p_O) (fun _ ↦ 0) x t := by
  rw [(hasFDerivAt_unicycleBarrier_state (R_O := R_O) (δ := 0) hp).fderiv]
  simp only [zero_mul, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, planarPosCLM_apply,
    planarPos_controlAffineRhs_backup, unicycleBackupBarrier_apply, sub_zero]

/-- For a stationary obstacle `p_O`, the Lie derivative of `unicycleBackupBarrier` along the
backup controller `unicycleBackupController` decomposes into a tangential speed term and a
turning term proportional to `nᵀ r tanh(nᵀ r / ε)`. -/
theorem unicycleBackupBarrier_lieDeriv_stationary {v_max ω_max ε : ℝ}
    {p_O : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O) :
    fderiv ℝ (fun y ↦ unicycleBackupBarrier v_max (fun _ ↦ p_O) (fun _ ↦ 0) y t) x
        (controlAffineRhs unicycleDrift unicycleInputMatrix x
          (unicycleBackupController v_max ω_max ε (fun _ ↦ p_O) x t)) =
      v_max ^ 2 * (obstacleDist (planarPos x) p_O)⁻¹ *
          (1 - ⟪obstacleNormal (planarPos x) p_O, headingVec (x 2)⟫_ℝ ^ 2) +
        v_max * ω_max * ⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ *
          Real.tanh (⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ / ε) := by
  have hp_pos := planarPos_controlAffineRhs_backup v_max ω_max ε (fun _ ↦ p_O) x t
  have hcoord2 := (unicycleRhs_coords x (unicycleBackupController v_max ω_max ε
    (fun _ ↦ p_O) x t)).2.2
  have hproj2 :
      (EuclideanSpace.proj (2 : Fin 3))
          (controlAffineRhs unicycleDrift unicycleInputMatrix x
            (unicycleBackupController v_max ω_max ε (fun _ ↦ p_O) x t)) =
        ω_max * Real.tanh (⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ / ε) := by
    change controlAffineRhs unicycleDrift unicycleInputMatrix x _ 2 = _
    rw [hcoord2]; simp [unicycleBackupController_apply]
  rw [(hasFDerivAt_unicycleBackupBarrier_state (v_max := v_max)
    (p_O := fun _ ↦ p_O) (pDot_O := fun _ ↦ 0) hp).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, planarPosCLM_apply, smul_apply, smul_eq_mul, sub_zero,
    hp_pos, hproj2, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [inner_proj_headingVec]
  ring

private lemma mul_tanh_div_nonneg {y ε : ℝ} (hε : 0 < ε) : 0 ≤ y * Real.tanh (y / ε) := by
  have hc : 0 < Real.cosh (y / ε) := Real.cosh_pos _
  rw [Real.tanh_eq_sinh_div_cosh]
  have h1 : 0 ≤ (y / ε) * Real.sinh (y / ε) := by
    by_cases hy : 0 ≤ y / ε
    · exact mul_nonneg hy (Real.sinh_nonneg_iff.mpr hy)
    · have hy' : y / ε ≤ 0 := le_of_not_ge hy
      exact mul_nonneg_of_nonpos_of_nonpos hy' (Real.sinh_nonpos_iff.mpr hy')
  rw [show y * (Real.sinh (y / ε) / Real.cosh (y / ε)) =
      (ε / Real.cosh (y / ε)) * ((y / ε) * Real.sinh (y / ε)) by field_simp [hε.ne', hc.ne']]
  exact mul_nonneg (div_nonneg hε.le hc.le) h1

/-- Under `0 ≤ v_max`, `0 ≤ ω_max`, and `0 < ε`, the stationary-obstacle Lie derivative of
`unicycleBackupBarrier` along `unicycleBackupController` is nonnegative away from `p_O`. -/
theorem unicycleBackupBarrier_lieDeriv_stationary_nonneg {v_max ω_max ε : ℝ}
    (hv : 0 ≤ v_max) (hω : 0 ≤ ω_max) (hε : 0 < ε)
    {p_O : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hp : planarPos x ≠ p_O) :
    0 ≤ fderiv ℝ (fun y ↦ unicycleBackupBarrier v_max (fun _ ↦ p_O) (fun _ ↦ 0) y t) x
        (controlAffineRhs unicycleDrift unicycleInputMatrix x
          (unicycleBackupController v_max ω_max ε (fun _ ↦ p_O) x t)) := by
  rw [unicycleBackupBarrier_lieDeriv_stationary hp]
  have hcs : |⟪obstacleNormal (planarPos x) p_O, headingVec (x 2)⟫_ℝ| ≤ 1 := by
    calc |⟪obstacleNormal (planarPos x) p_O, headingVec (x 2)⟫_ℝ|
        ≤ ‖obstacleNormal (planarPos x) p_O‖ * ‖headingVec (x 2)‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_obstacleNormal hp, norm_headingVec, mul_one]
  have hsq : ⟪obstacleNormal (planarPos x) p_O, headingVec (x 2)⟫_ℝ ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hD : 0 ≤ (obstacleDist (planarPos x) p_O)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have ht1 : 0 ≤ v_max ^ 2 * (obstacleDist (planarPos x) p_O)⁻¹ *
      (1 - ⟪obstacleNormal (planarPos x) p_O, headingVec (x 2)⟫_ℝ ^ 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hD) (sub_nonneg.mpr hsq)
  have ht2 : 0 ≤ v_max * ω_max * ⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ *
      Real.tanh (⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ / ε) := by
    rw [show v_max * ω_max * ⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ *
        Real.tanh (⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ / ε) =
        (v_max * ω_max) * (⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ *
          Real.tanh (⟪obstacleNormal (planarPos x) p_O, headingPerpVec (x 2)⟫_ℝ / ε)) by ring]
    exact mul_nonneg (mul_nonneg hv hω) (mul_tanh_div_nonneg hε)
  exact add_nonneg ht1 ht2

/-- On the joint stationary-obstacle backup set $\{h \ge 0\} \cap \{h_{\rm b} \ge 0\}$ with
$\delta = 0$, $R_{\rm O} > 0$, $v_{\max} \ge 0$, $\omega_{\max} \ge 0$, and $\varepsilon > 0$,
every state avoids the obstacle center and has nonnegative Lie derivatives of both
`unicycleBarrier` and `unicycleBackupBarrier` along `unicycleBackupController`. -/
theorem unicycle_stationary_backupSet_subtangential {R_O v_max ω_max ε : ℝ}
    (hR : 0 < R_O) (hv : 0 ≤ v_max) (hω : 0 ≤ ω_max) (hε : 0 < ε)
    {p_O : EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin 3) |
      0 ≤ unicycleBarrier R_O 0 (fun _ ↦ p_O) x t ∧
      0 ≤ unicycleBackupBarrier v_max (fun _ ↦ p_O) (fun _ ↦ 0) x t}) :
    planarPos x ≠ p_O ∧
      0 ≤ fderiv ℝ (fun y ↦ unicycleBarrier R_O 0 (fun _ ↦ p_O) y t) x
        (controlAffineRhs unicycleDrift unicycleInputMatrix x
          (unicycleBackupController v_max ω_max ε (fun _ ↦ p_O) x t)) ∧
      0 ≤ fderiv ℝ (fun y ↦ unicycleBackupBarrier v_max (fun _ ↦ p_O) (fun _ ↦ 0) y t) x
        (controlAffineRhs unicycleDrift unicycleInputMatrix x
          (unicycleBackupController v_max ω_max ε (fun _ ↦ p_O) x t)) := by
  have hmem :
      0 ≤ unicycleBarrier R_O 0 (fun _ ↦ p_O) x t ∧
        0 ≤ unicycleBackupBarrier v_max (fun _ ↦ p_O) (fun _ ↦ 0) x t := hx
  have hnorm : R_O ≤ ‖planarPos x - p_O‖ := by
    have h0 : 0 ≤ unicycleBarrier R_O 0 (fun _ ↦ p_O) x t := hmem.1
    simp only [unicycleBarrier_apply, obstacleDist_apply, zero_mul, add_zero] at h0
    linarith
  have hp : planarPos x ≠ p_O :=
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hR hnorm))
  refine ⟨hp, ?_, unicycleBackupBarrier_lieDeriv_stationary_nonneg hv hω hε hp⟩
  rw [unicycleBarrier_lieDeriv_stationary hp]
  exact hmem.2

/-- Sinusoidal obstacle trajectory $p_{\rm O}(t) = [\xi_{\rm O},\ \bar{\eta}_{\rm O} -
A_\eta \sin(\Omega t) / \Omega]^\top$. -/
def sinusoidalObstaclePos (ξ_O η_bar A_η Ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![ξ_O, η_bar - A_η * Real.sin (Ω * t) / Ω]

theorem sinusoidalObstaclePos_def (ξ_O η_bar A_η Ω t : ℝ) :
    sinusoidalObstaclePos ξ_O η_bar A_η Ω t =
      WithLp.toLp 2 ![ξ_O, η_bar - A_η * Real.sin (Ω * t) / Ω] :=
  rfl

@[simp]
theorem sinusoidalObstaclePos_apply (ξ_O η_bar A_η Ω t : ℝ) :
    sinusoidalObstaclePos ξ_O η_bar A_η Ω t =
      WithLp.toLp 2 ![ξ_O, η_bar - A_η * Real.sin (Ω * t) / Ω] :=
  rfl

/-- Velocity $\dot{p}_{\rm O}(t) = [0,\ -A_\eta \cos(\Omega t)]^\top$ of the sinusoidal
moving obstacle for $\Omega \ne 0$. -/
def sinusoidalObstacleVel (A_η Ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -A_η * Real.cos (Ω * t)]

theorem sinusoidalObstacleVel_def (A_η Ω t : ℝ) :
    sinusoidalObstacleVel A_η Ω t = WithLp.toLp 2 ![0, -A_η * Real.cos (Ω * t)] :=
  rfl

@[simp]
theorem sinusoidalObstacleVel_apply (A_η Ω t : ℝ) :
    sinusoidalObstacleVel A_η Ω t = WithLp.toLp 2 ![0, -A_η * Real.cos (Ω * t)] :=
  rfl

/-- Acceleration $\ddot{p}_{\rm O}(t) = [0,\ A_\eta \Omega \sin(\Omega t)]^\top$ of the
sinusoidal moving obstacle. -/
def sinusoidalObstacleAcc (A_η Ω t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, A_η * Ω * Real.sin (Ω * t)]

theorem sinusoidalObstacleAcc_def (A_η Ω t : ℝ) :
    sinusoidalObstacleAcc A_η Ω t = WithLp.toLp 2 ![0, A_η * Ω * Real.sin (Ω * t)] :=
  rfl

@[simp]
theorem sinusoidalObstacleAcc_apply (A_η Ω t : ℝ) :
    sinusoidalObstacleAcc A_η Ω t = WithLp.toLp 2 ![0, A_η * Ω * Real.sin (Ω * t)] :=
  rfl

/-- Exact velocity derivative $\frac{\mathrm{d}}{\mathrm{d}t} p_{\rm O}(t) =
\dot{p}_{\rm O}(t)$ for $\Omega \ne 0$. -/
theorem hasDerivAt_sinusoidalObstaclePos {ξ_O η_bar A_η Ω : ℝ} (hΩ : Ω ≠ 0) (t : ℝ) :
    HasDerivAt (sinusoidalObstaclePos ξ_O η_bar A_η Ω) (sinusoidalObstacleVel A_η Ω t) t := by
  have harg : HasDerivAt (fun s ↦ Ω * s) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  have hsin : HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Real.cos (Ω * t) * Ω) t :=
    (Real.hasDerivAt_sin (Ω * t)).comp t harg
  have hη :
      HasDerivAt (fun s ↦ η_bar - A_η * Real.sin (Ω * s) / Ω) (-A_η * Real.cos (Ω * t)) t := by
    convert ((hsin.const_mul A_η).div_const Ω).const_sub η_bar using 1
    field_simp [hΩ]
  exact hasDerivAt_piLp2 (hasDerivAt_const t ξ_O) hη

/-- Exact acceleration derivative $\frac{\mathrm{d}}{\mathrm{d}t} \dot{p}_{\rm O}(t) =
\ddot{p}_{\rm O}(t)$. -/
theorem hasDerivAt_sinusoidalObstacleVel (A_η Ω t : ℝ) :
    HasDerivAt (sinusoidalObstacleVel A_η Ω) (sinusoidalObstacleAcc A_η Ω t) t := by
  have harg : HasDerivAt (fun s ↦ Ω * s) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  have hcos : HasDerivAt (fun s ↦ Real.cos (Ω * s)) (-Real.sin (Ω * t) * Ω) t :=
    (Real.hasDerivAt_cos (Ω * t)).comp t harg
  have hη : HasDerivAt (fun s ↦ -A_η * Real.cos (Ω * s)) (A_η * Ω * Real.sin (Ω * t)) t := by
    convert hcos.const_mul (-A_η) using 1
    ring
  exact hasDerivAt_piLp2 (hasDerivAt_const t 0) hη

end UnicycleExample

end Papers.arxiv_2303_03247
