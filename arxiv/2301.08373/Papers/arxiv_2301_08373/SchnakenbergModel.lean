module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob C. Vandenberg, Mark B. Flegg, "Turing
   pattern or system heterogeneity? A numerical continuation approach to assessing the role of
   Turing instabilities in heterogeneous reaction-diffusion systems", arXiv:2301.08373 (v1),
   https://arxiv.org/abs/2301.08373v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NeumannBVP.Spectral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2301_08373.IntervalBridge

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Heterogeneous Schnakenberg Model, Dispersion Relation, and Resonant Obstructions

Formalization of the parameterized heterogeneous Schnakenberg reaction-diffusion system,
unit total production conservation, canonical spatial-average decomposition, unique homogeneous
steady state, reaction Jacobian, modal dispersion matrix $\mathsf{A}_m$, quadratic determinant
formula, Hurwitz eigenvalue criteria, unique unstable wavenumber and linear operator
invertibility at the benchmark parameters $(d, \gamma, \beta_0) = (1/40, 1, 4/5)$, resonant
Fredholm continuation obstruction along the $\Lambda_n = 0$ curves, and odd-$n$ spatial
reflection symmetry ($\theta \mapsto -\theta$) from Sections 2.2.1, 3.1, and 3.2 of Vandenberg
and Flegg (`arXiv:2301.08373v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_08373.schnakenbergDiff`, `schnakenbergBeta`, `schnakenbergEta`,
  `schnakenbergBeta_add_schnakenbergEta`.
* `Papers.arxiv_2301_08373.schnakenbergReaction`, `schnakenbergHomReaction`,
  `schnakenbergFluctuation`, `schnakenbergReaction_eq_hom_add_fluctuation`,
  `avgReaction_schnakenbergReaction`, `hetFluctuation_schnakenbergReaction`.
* `Papers.arxiv_2301_08373.schnakenbergBaseState0`, `isHomogeneousSteadyState_schnakenberg_iff`,
  `schnakenbergJacobian0`, `hasFDerivAt_schnakenbergHomReaction_baseState0`,
  `det_schnakenbergJacobian0`, `trace_schnakenbergJacobian0`.
* `Papers.arxiv_2301_08373.schnakenbergModeMatrix`, `trace_schnakenbergModeMatrix`,
  `det_schnakenbergModeMatrix`, `det_schnakenbergModeMatrix_eq_mul_of_roots`,
  `schnakenbergModeMatrix_charpoly_re_eq_zero_iff`, `exists_schnakenbergModeMatrix_pos_re_iff`,
  `forall_schnakenbergModeMatrix_neg_re_iff`.
* `Papers.arxiv_2301_08373.schnakenberg_gamma_one_unique_unstable_mode`,
  `isInvertible_neumannLinearOp_schnakenberg_gamma_one`,
  `exists_two_resonant_gamma_schnakenberg`.
* `Papers.arxiv_2301_08373.schnakenbergAdjointNullVec`, `schnakenbergAdjointMode`,
  `neumannLinearOp_schnakenbergAdjointMode`,
  `integral_dotProduct_schnakenbergFluctuation_adjointMode`,
  `not_exists_schnakenberg_hasDerivAt_continuation_of_det_eq_zero`.
* `Papers.arxiv_2301_08373.spatialReflect1D`,
  `isParameterizedSteadyState_schnakenberg_reflect_odd`, `sSup_spatialReflect1D_Icc`.

## Source correspondence

* , –
  (`main.tex:422–433`): `schnakenbergDiff`, `schnakenbergBeta`, `schnakenbergEta`,
  `schnakenbergBeta_add_schnakenbergEta`, `schnakenbergReaction`, `schnakenbergHomReaction`,
  `schnakenbergFluctuation`, `schnakenbergReaction_eq_hom_add_fluctuation`,
  `avgReaction_schnakenbergReaction`, `hetFluctuation_schnakenbergReaction`.
* Homogeneous steady state and Jacobian (`main.tex:424–427, 632, 790`): `schnakenbergBaseState0`,
  `isHomogeneousSteadyState_schnakenberg_iff`, `schnakenbergJacobian0`,
  `hasFDerivAt_schnakenbergHomReaction_baseState0`, `det_schnakenbergJacobian0`,
  `trace_schnakenbergJacobian0`.
* Modal dispersion, benchmark $\gamma = 1$ instability, and $\Lambda_n = 0$ Fredholm obstruction
  (`main.tex:632, 661, 783, 790–792`): `schnakenbergModeMatrix`, `trace_schnakenbergModeMatrix`,
  `det_schnakenbergModeMatrix`, `det_schnakenbergModeMatrix_eq_mul_of_roots`,
  `schnakenbergModeMatrix_charpoly_re_eq_zero_iff`, `exists_schnakenbergModeMatrix_pos_re_iff`,
  `forall_schnakenbergModeMatrix_neg_re_iff`, `schnakenberg_gamma_one_unique_unstable_mode`,
  `isInvertible_neumannLinearOp_schnakenberg_gamma_one`, `schnakenbergAdjointNullVec`,
  `schnakenbergAdjointMode`, `integral_dotProduct_schnakenbergFluctuation_adjointMode`,
  `not_exists_schnakenberg_hasDerivAt_continuation_of_det_eq_zero`.
* Mirror symmetry under $\theta \mapsto -\theta$ (`main.tex:663`): `spatialReflect1D`,
  `isParameterizedSteadyState_schnakenberg_reflect_odd`, `sSup_spatialReflect1D_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08373

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix Real

/-! ### 1. Heterogeneous Schnakenberg kinetics and canonical spatial-average decomposition -/

section Kinetics

/-- Dimensionless diffusion vector `![1, d]` of the two-species Schnakenberg system. -/
def schnakenbergDiff (d : ℝ) : Fin 2 → ℝ := ![1, d]

theorem schnakenbergDiff_def (d : ℝ) : schnakenbergDiff d = ![1, d] := by rfl

@[simp, grind =]
theorem schnakenbergDiff_zero (d : ℝ) : schnakenbergDiff d 0 = 1 := by rfl

@[simp, grind =]
theorem schnakenbergDiff_one (d : ℝ) : schnakenbergDiff d 1 = d := by rfl

/-- Spatially modulated substrate production rate
$\beta(x) = \beta_0 (1 + \theta \cos(n \pi x))$. -/
def schnakenbergBeta (β0 θ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  β0 * (1 + θ * Real.cos ((n : ℝ) * π * x))

theorem schnakenbergBeta_def (β0 θ : ℝ) (n : ℕ) (x : ℝ) :
    schnakenbergBeta β0 θ n x = β0 * (1 + θ * Real.cos ((n : ℝ) * π * x)) := by rfl

/-- Complementary activator production rate $\eta(x) = 1 - \beta(x)$. -/
def schnakenbergEta (β0 θ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 - schnakenbergBeta β0 θ n x

theorem schnakenbergEta_def (β0 θ : ℝ) (n : ℕ) (x : ℝ) :
    schnakenbergEta β0 θ n x = 1 - schnakenbergBeta β0 θ n x := by rfl

/-- Pointwise conservation of combined substrate and activator production:
$\beta(x) + \eta(x) = 1$. -/
@[simp]
theorem schnakenbergBeta_add_schnakenbergEta (β0 θ : ℝ) (n : ℕ) (x : ℝ) :
    schnakenbergBeta β0 θ n x + schnakenbergEta β0 θ n x = 1 := by
  rw [schnakenbergEta_def]
  ring

@[simp]
theorem schnakenbergBeta_theta_zero (β0 : ℝ) (n : ℕ) (x : ℝ) :
    schnakenbergBeta β0 0 n x = β0 := by
  rw [schnakenbergBeta_def]
  ring

@[simp]
theorem schnakenbergEta_theta_zero (β0 : ℝ) (n : ℕ) (x : ℝ) :
    schnakenbergEta β0 0 n x = 1 - β0 := by
  rw [schnakenbergEta_def, schnakenbergBeta_theta_zero]

/-- Full heterogeneous Schnakenberg reaction vector
$\mathbf{F}((u, v), x) = (-u v^2 + \beta(x),\, u v^2 - v + \eta(x))$. -/
def schnakenbergReaction (β0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![-u 0 * u 1 ^ 2 + schnakenbergBeta β0 θ n (x 0),
    u 0 * u 1 ^ 2 - u 1 + schnakenbergEta β0 θ n (x 0)]

theorem schnakenbergReaction_def (β0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergReaction β0 θ n u x =
      ![-u 0 * u 1 ^ 2 + schnakenbergBeta β0 θ n (x 0),
        u 0 * u 1 ^ 2 - u 1 + schnakenbergEta β0 θ n (x 0)] := by rfl

@[simp, grind =]
theorem schnakenbergReaction_zero (β0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergReaction β0 θ n u x 0 = -u 0 * u 1 ^ 2 + schnakenbergBeta β0 θ n (x 0) := by rfl

@[simp, grind =]
theorem schnakenbergReaction_one (β0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergReaction β0 θ n u x 1 =
      u 0 * u 1 ^ 2 - u 1 + schnakenbergEta β0 θ n (x 0) := by rfl

/-- Homogeneous Schnakenberg reaction vector
$\hat{\mathbf{F}}(u, v) = (-u v^2 + \beta_0,\, u v^2 - v + (1 - \beta_0))$. -/
def schnakenbergHomReaction (β0 : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-u 0 * u 1 ^ 2 + β0, u 0 * u 1 ^ 2 - u 1 + (1 - β0)]

theorem schnakenbergHomReaction_def (β0 : ℝ) (u : Fin 2 → ℝ) :
    schnakenbergHomReaction β0 u = ![-u 0 * u 1 ^ 2 + β0, u 0 * u 1 ^ 2 - u 1 + (1 - β0)] := by
  rfl

@[simp, grind =]
theorem schnakenbergHomReaction_apply_zero (β0 : ℝ) (u : Fin 2 → ℝ) :
    schnakenbergHomReaction β0 u 0 = -u 0 * u 1 ^ 2 + β0 := by rfl

@[simp, grind =]
theorem schnakenbergHomReaction_apply_one (β0 : ℝ) (u : Fin 2 → ℝ) :
    schnakenbergHomReaction β0 u 1 = u 0 * u 1 ^ 2 - u 1 + (1 - β0) := by rfl

/-- Unit-amplitude heterogeneous Schnakenberg production fluctuation
$\mathbf{G}((u, v), x) = (\beta_0 \cos(n \pi x_0),\, -\beta_0 \cos(n \pi x_0))$. -/
def schnakenbergFluctuation (β0 : ℝ) (n : ℕ) (_u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 → ℝ :=
  ![β0 * Real.cos ((n : ℝ) * π * x 0), -β0 * Real.cos ((n : ℝ) * π * x 0)]

theorem schnakenbergFluctuation_def (β0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergFluctuation β0 n u x =
      ![β0 * Real.cos ((n : ℝ) * π * x 0), -β0 * Real.cos ((n : ℝ) * π * x 0)] := by rfl

@[simp, grind =]
theorem schnakenbergFluctuation_apply_zero (β0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergFluctuation β0 n u x 0 = β0 * Real.cos ((n : ℝ) * π * x 0) := by rfl

@[simp, grind =]
theorem schnakenbergFluctuation_apply_one (β0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergFluctuation β0 n u x 1 = -β0 * Real.cos ((n : ℝ) * π * x 0) := by rfl

/-- Linear-in-$\theta$ splitting $\mathbf{F}_\theta = \hat{\mathbf{F}} + \theta \mathbf{G}$ for
the heterogeneous Schnakenberg reaction. -/
theorem schnakenbergReaction_eq_hom_add_fluctuation (β0 θ : ℝ) (n : ℕ) (u : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    schnakenbergReaction β0 θ n u x =
      schnakenbergHomReaction β0 u + θ • schnakenbergFluctuation β0 n u x := by
  ext i
  fin_cases i <;> simp [schnakenbergBeta_def, schnakenbergEta_def] <;> ring

private lemma integrableOn_schnakenbergFluctuation (β0 : ℝ) (n : ℕ) (u : Fin 2 → ℝ) :
    IntegrableOn (schnakenbergFluctuation β0 n u)
      (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) volume :=
  integrableOn_intervalDomain_zero_one_of_continuousOn
    (g := fun t : ℝ ↦ ![β0 * Real.cos ((n : ℝ) * π * t), -β0 * Real.cos ((n : ℝ) * π * t)])
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).continuousOn

private lemma integral_schnakenbergFluctuation_eq_zero (β0 : ℝ) {n : ℕ} (hn : 0 < n)
    (u : Fin 2 → ℝ) :
    ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      schnakenbergFluctuation β0 n u x = 0 := by
  have hn_pi : (n : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') Real.pi_ne_zero
  have hint_cos : ∫ t in (0 : ℝ)..1, Real.cos (((n : ℝ) * π) * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) hn_pi, integral_cos, mul_one,
      mul_zero, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, smul_zero]
  ext i
  rw [eval_integral (integrable_pi_iff.mp (integrableOn_schnakenbergFluctuation β0 n u))]
  fin_cases i
  · change ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        β0 * Real.cos (((n : ℝ) * π) * x 0) = 0
    rw [setIntegral_intervalDomain_zero_one (fun t ↦ β0 * Real.cos (((n : ℝ) * π) * t)),
      intervalIntegral.integral_const_mul, hint_cos, mul_zero]
  · change ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        -β0 * Real.cos (((n : ℝ) * π) * x 0) = 0
    rw [setIntegral_intervalDomain_zero_one (fun t ↦ -β0 * Real.cos (((n : ℝ) * π) * t)),
      intervalIntegral.integral_const_mul, hint_cos, mul_zero]

/-- For every spatial wavenumber $n \ge 1$, the canonical spatial average `avgReaction` of the
full heterogeneous Schnakenberg reaction ($\theta = 1$) on `(0, 1)` equals
`schnakenbergHomReaction β0`. -/
theorem avgReaction_schnakenbergReaction (β0 : ℝ) {n : ℕ} (hn : 0 < n) (u : Fin 2 → ℝ) :
    avgReaction (TauCeti.PDE.intervalDomain 0 1) (schnakenbergReaction β0 1 n) u =
      schnakenbergHomReaction β0 u := by
  have hvol : 0 < (volume (TauCeti.PDE.intervalDomain 0 1 :
      Set (EuclideanSpace ℝ (Fin 1)))).toReal := by
    rw [toReal_volume_intervalDomain_zero_one]
    exact zero_lt_one
  refine avgReaction_of_additive hvol (integrableOn_schnakenbergFluctuation β0 n u)
    (integral_schnakenbergFluctuation_eq_zero β0 hn u) fun x _ ↦ ?_
  simpa using schnakenbergReaction_eq_hom_add_fluctuation β0 1 n u x

/-- For every spatial wavenumber $n \ge 1$, the canonical zero-mean fluctuation `hetFluctuation`
of the full heterogeneous Schnakenberg reaction ($\theta = 1$) on `(0, 1)` equals
`schnakenbergFluctuation β0 n`. -/
theorem hetFluctuation_schnakenbergReaction (β0 : ℝ) {n : ℕ} (hn : 0 < n) (u : Fin 2 → ℝ)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :
    hetFluctuation (TauCeti.PDE.intervalDomain 0 1) (schnakenbergReaction β0 1 n) u x =
      schnakenbergFluctuation β0 n u x := by
  have hvol : 0 < (volume (TauCeti.PDE.intervalDomain 0 1 :
      Set (EuclideanSpace ℝ (Fin 1)))).toReal := by
    rw [toReal_volume_intervalDomain_zero_one]
    exact zero_lt_one
  refine hetFluctuation_of_additive (F0 := schnakenbergHomReaction β0) hvol
    (integrableOn_schnakenbergFluctuation β0 n u)
    (integral_schnakenbergFluctuation_eq_zero β0 hn u) (fun y _ ↦ ?_) hx
  simpa using schnakenbergReaction_eq_hom_add_fluctuation β0 1 n u y

end Kinetics

/-! ### 2. Unique uniform base state and reaction Jacobian -/

section BaseStateAndJacobian

/-- Unique uniform steady state $\mathbf{u}_0 = (\beta_0, 1)$ of the homogeneous Schnakenberg
system. -/
def schnakenbergBaseState0 (β0 : ℝ) : Fin 2 → ℝ := ![β0, 1]

theorem schnakenbergBaseState0_def (β0 : ℝ) : schnakenbergBaseState0 β0 = ![β0, 1] := by rfl

@[simp, grind =]
theorem schnakenbergBaseState0_zero (β0 : ℝ) : schnakenbergBaseState0 β0 0 = β0 := by rfl

@[simp, grind =]
theorem schnakenbergBaseState0_one (β0 : ℝ) : schnakenbergBaseState0 β0 1 = 1 := by rfl

/-- Across all of $\mathbb{R}^2$, `schnakenbergBaseState0 β0 = ![β0, 1]` is the unique uniform
steady state of `schnakenbergHomReaction β0`. -/
theorem isHomogeneousSteadyState_schnakenberg_iff (β0 : ℝ) (u : Fin 2 → ℝ) :
    IsHomogeneousSteadyState (schnakenbergHomReaction β0) u ↔ u = schnakenbergBaseState0 β0 := by
  rw [isHomogeneousSteadyState_iff_forall]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [schnakenbergHomReaction_apply_zero, schnakenbergHomReaction_apply_one] at h0 h1
    have hu1 : u 1 = 1 := by linarith
    have hu0 : u 0 = β0 := by
      rw [hu1] at h0
      linarith
    ext i
    fin_cases i
    · simpa using hu0
    · simpa using hu1
  · rintro rfl i
    fin_cases i <;> simp

/-- Homogeneous reaction Jacobian $\mathsf{J}_{\hat{\mathbf{F}}}(\mathbf{u}_0) =
\begin{pmatrix} -1 & -2\beta_0 \\ 1 & 2\beta_0 - 1 \end{pmatrix}$ at `schnakenbergBaseState0 β0`. -/
def schnakenbergJacobian0 (β0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, -2 * β0], ![1, 2 * β0 - 1]]

theorem schnakenbergJacobian0_def (β0 : ℝ) :
    schnakenbergJacobian0 β0 = Matrix.of ![![-1, -2 * β0], ![1, 2 * β0 - 1]] := by rfl

@[simp, grind =]
theorem schnakenbergJacobian0_zero_zero (β0 : ℝ) : schnakenbergJacobian0 β0 0 0 = -1 := by rfl

@[simp, grind =]
theorem schnakenbergJacobian0_zero_one (β0 : ℝ) : schnakenbergJacobian0 β0 0 1 = -2 * β0 := by
  rfl

@[simp, grind =]
theorem schnakenbergJacobian0_one_zero (β0 : ℝ) : schnakenbergJacobian0 β0 1 0 = 1 := by rfl

@[simp, grind =]
theorem schnakenbergJacobian0_one_one (β0 : ℝ) : schnakenbergJacobian0 β0 1 1 = 2 * β0 - 1 := by
  rfl

/-- Exact Fréchet derivative of `schnakenbergHomReaction β0` at `schnakenbergBaseState0 β0`. -/
theorem hasFDerivAt_schnakenbergHomReaction_baseState0 (β0 : ℝ) :
    HasFDerivAt (schnakenbergHomReaction β0)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (schnakenbergJacobian0 β0)))
      (schnakenbergBaseState0 β0) := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' (schnakenbergJacobian0 β0))
  let L_coord : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp L
  have hpi : HasFDerivAt (fun x i ↦ schnakenbergHomReaction β0 x i)
      (ContinuousLinearMap.pi L_coord) (schnakenbergBaseState0 β0) := by
    rw [hasFDerivAt_pi]
    intro i
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hsq : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1 ^ 2) (p1 + p1)
        (schnakenbergBaseState0 β0) := by
      refine (p1.hasFDerivAt (x := schnakenbergBaseState0 β0) |>.pow 2).congr_fderiv ?_
      ext v
      simp [p1]; ring
    fin_cases i
    · have h0 := ((p0.hasFDerivAt.neg.mul hsq).add_const β0)
      refine h0.congr_fderiv ?_
      ext v
      simp [L_coord, L, p0, p1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · have h1 := (((p0.hasFDerivAt.mul hsq).sub p1.hasFDerivAt).add_const (1 - β0))
      refine h1.congr_fderiv ?_
      ext v
      simp [L_coord, L, p0, p1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  exact hpi.congr_fderiv (by ext v i; rfl)

/-- The homogeneous Schnakenberg reaction Jacobian has unit determinant for all $\beta_0 \in
\mathbb{R}$ and is therefore always nonsingular. -/
@[simp]
theorem det_schnakenbergJacobian0 (β0 : ℝ) : (schnakenbergJacobian0 β0).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Trace of the homogeneous Schnakenberg reaction Jacobian:
$\mathrm{tr}\,\mathsf{J}_{\hat{\mathbf{F}}}(\mathbf{u}_0) = 2\beta_0 - 2$. -/
@[simp]
theorem trace_schnakenbergJacobian0 (β0 : ℝ) : (schnakenbergJacobian0 β0).trace = 2 * β0 - 2 := by
  rw [Matrix.trace_fin_two]
  simp
  ring

/-- Diffusionless trace stability criterion:
$\mathrm{tr}\,\mathsf{J}_{\hat{\mathbf{F}}}(\mathbf{u}_0) < 0 \iff \beta_0 < 1$. -/
theorem trace_schnakenbergJacobian0_lt_zero_iff (β0 : ℝ) :
    (schnakenbergJacobian0 β0).trace < 0 ↔ β0 < 1 := by
  rw [trace_schnakenbergJacobian0]
  constructor <;> intro h <;> linarith

end BaseStateAndJacobian

/-! ### 3. Modal dispersion matrix $\mathsf{A}_m$, quadratic determinant, and Hurwitz criteria -/

section Dispersion

/-- The $m$-th Schnakenberg modal matrix
$\mathsf{A}_m = -(m\pi)^2 \mathrm{diag}(1, d) + \gamma \mathsf{J}_{\hat{\mathbf{F}}}(\mathbf{u}_0)$
on `[0, 1]`. -/
def schnakenbergModeMatrix (d γ β0 : ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ODE.neumannModeMatrix 0 1 2 (schnakenbergDiff d) (γ • schnakenbergJacobian0 β0) m

theorem schnakenbergModeMatrix_def (d γ β0 : ℝ) (m : ℕ) :
    schnakenbergModeMatrix d γ β0 m =
      ODE.neumannModeMatrix 0 1 2 (schnakenbergDiff d) (γ • schnakenbergJacobian0 β0) m := by rfl

@[simp]
theorem schnakenbergModeMatrix_zero (d γ β0 : ℝ) :
    schnakenbergModeMatrix d γ β0 0 = γ • schnakenbergJacobian0 β0 := by
  rw [schnakenbergModeMatrix_def, ODE.neumannModeMatrix_zero]

/-- Exact trace of the $m$-th Schnakenberg modal matrix:
$\mathrm{tr}(\mathsf{A}_m) = -(1 + d)(m\pi)^2 + \gamma(2\beta_0 - 2)$. -/
theorem trace_schnakenbergModeMatrix (d γ β0 : ℝ) (m : ℕ) :
    (schnakenbergModeMatrix d γ β0 m).trace = -(1 + d) * ((m : ℝ) * π) ^ 2 + γ * (2 * β0 - 2) := by
  rw [schnakenbergModeMatrix_def, Matrix.trace_fin_two]
  simp
  ring

/-- For $d \ge 0$, $\gamma > 0$, and $\beta_0 < 1$, every mode $m \in \mathbb{N}$ has strictly
negative trace $\mathrm{tr}(\mathsf{A}_m) < 0$. -/
theorem trace_schnakenbergModeMatrix_neg {d γ β0 : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ) (hβ0 : β0 < 1)
    (m : ℕ) : (schnakenbergModeMatrix d γ β0 m).trace < 0 := by
  rw [trace_schnakenbergModeMatrix]
  have h1 : 0 ≤ (1 + d) * ((m : ℝ) * π) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : γ * (2 * β0 - 2) < 0 := mul_neg_of_pos_of_neg hγ (by linarith)
  linarith

/-- Exact quadratic-in-$\gamma$ determinant formula for $\mathsf{A}_m$:
$\det(\mathsf{A}_m) = \gamma^2 - (2\beta_0 - 1 - d)(m\pi)^2 \gamma + d(m\pi)^4$. -/
theorem det_schnakenbergModeMatrix (d γ β0 : ℝ) (m : ℕ) :
    (schnakenbergModeMatrix d γ β0 m).det =
      γ ^ 2 - (2 * β0 - 1 - d) * ((m : ℝ) * π) ^ 2 * γ + d * ((m : ℝ) * π) ^ 4 := by
  rw [schnakenbergModeMatrix_def, Matrix.det_fin_two]
  simp
  ring

/-- Monic quadratic factorization: if $\gamma_1 \ne \gamma_2$ both satisfy
$\det(\mathsf{A}_m(\gamma_i)) = 0$, then $\det(\mathsf{A}_m(\gamma)) =
(\gamma - \gamma_1)(\gamma - \gamma_2)$ for all $\gamma \in \mathbb{R}$; hence at most two values
of $\gamma$ solve $\det(\mathsf{A}_m) = 0$ and $\det(\mathsf{A}_m) < 0$ strictly between them. -/
theorem det_schnakenbergModeMatrix_eq_mul_of_roots {d γ₁ γ₂ β0 : ℝ} {m : ℕ} (hne : γ₁ ≠ γ₂)
    (h1 : (schnakenbergModeMatrix d γ₁ β0 m).det = 0)
    (h2 : (schnakenbergModeMatrix d γ₂ β0 m).det = 0) (γ : ℝ) :
    (schnakenbergModeMatrix d γ β0 m).det = (γ - γ₁) * (γ - γ₂) := by
  rw [det_schnakenbergModeMatrix] at h1 h2 ⊢
  have hdiff : (γ₁ - γ₂) * (γ₁ + γ₂ - (2 * β0 - 1 - d) * ((m : ℝ) * π) ^ 2) = 0 := by linarith
  have hsum : (2 * β0 - 1 - d) * ((m : ℝ) * π) ^ 2 = γ₁ + γ₂ := by
    have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hprod : d * ((m : ℝ) * π) ^ 4 = γ₁ * γ₂ := by
    rw [hsum] at h1
    linarith
  rw [hsum, hprod]
  ring

private lemma aeval_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    Polynomial.aeval μ A.charpoly = μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.charmatrix, sub_eq_add_neg]
  ring

private lemma charpoly_fin_two_re_im {A : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℂ}
    (hμ : Polynomial.aeval μ A.charpoly = 0) :
    μ.re ^ 2 - μ.im ^ 2 - A.trace * μ.re + A.det = 0 ∧
      μ.im * (2 * μ.re - A.trace) = 0 := by
  rw [aeval_charpoly_fin_two] at hμ
  have hre := congrArg Complex.re hμ
  have him := congrArg Complex.im hμ
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, add_zero, Complex.zero_im] at hre him
  exact ⟨by linarith, by linarith⟩

/-- Absence of strictly imaginary eigenvalues when $\mathrm{tr}(\mathsf{A}_m) < 0$: for $d \ge 0$,
$\gamma > 0$, and $\beta_0 < 1$, any root $\mu \in \mathbb{C}$ of the characteristic polynomial of
`schnakenbergModeMatrix d γ β0 m` satisfies $\mathrm{Re}(\mu) = 0 \iff \det(\mathsf{A}_m) = 0 \wedge
\mu = 0$. -/
theorem schnakenbergModeMatrix_charpoly_re_eq_zero_iff {d γ β0 : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ)
    (hβ0 : β0 < 1) (m : ℕ) {μ : ℂ}
    (hμ : Polynomial.aeval μ (schnakenbergModeMatrix d γ β0 m).charpoly = 0) :
    μ.re = 0 ↔ (schnakenbergModeMatrix d γ β0 m).det = 0 ∧ μ = 0 := by
  have htr := trace_schnakenbergModeMatrix_neg hd hγ hβ0 m
  constructor
  · intro hre
    obtain ⟨h1, h2⟩ := charpoly_fin_two_re_im hμ
    rw [hre] at h1 h2
    have him : μ.im = 0 := (mul_eq_zero.mp h2).resolve_right (by linarith)
    have hμ0 : μ = 0 := Complex.ext hre him
    rw [him] at h1
    exact ⟨by linarith, hμ0⟩
  · rintro ⟨_, rfl⟩
    exact Complex.zero_re

/-- Unstable modal eigenvalue criterion: for $d \ge 0$, $\gamma > 0$, and $\beta_0 < 1$, the modal
matrix `schnakenbergModeMatrix d γ β0 m` admits a characteristic root with positive real part if
and only if $\det(\mathsf{A}_m) < 0$. -/
theorem exists_schnakenbergModeMatrix_pos_re_iff {d γ β0 : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ)
    (hβ0 : β0 < 1) (m : ℕ) :
    (∃ μ : ℂ, Polynomial.aeval μ (schnakenbergModeMatrix d γ β0 m).charpoly = 0 ∧ 0 < μ.re) ↔
      (schnakenbergModeMatrix d γ β0 m).det < 0 := by
  set A := schnakenbergModeMatrix d γ β0 m
  have htr : A.trace < 0 := trace_schnakenbergModeMatrix_neg hd hγ hβ0 m
  constructor
  · rintro ⟨μ, hμ, hre⟩
    obtain ⟨h1, h2⟩ := charpoly_fin_two_re_im hμ
    have him : μ.im = 0 := (mul_eq_zero.mp h2).resolve_right (by linarith)
    rw [him] at h1
    nlinarith
  · intro hdet
    let disc : ℝ := A.trace ^ 2 - 4 * A.det
    have hdisc_gt : (-A.trace) ^ 2 < disc := by
      dsimp [disc]
      linarith
    have hsqrt_gt : -A.trace < √disc := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -A.trace)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
    let r : ℝ := (A.trace + √disc) / 2
    have hr_pos : 0 < r := by
      dsimp [r]
      linarith
    have hr_root : r ^ 2 - A.trace * r + A.det = 0 := by
      have hsq : √disc ^ 2 = disc := Real.sq_sqrt (by dsimp [disc]; nlinarith)
      dsimp [r]
      linear_combination (1 / 4 : ℝ) * hsq
    refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
    rw [aeval_charpoly_fin_two]
    exact_mod_cast hr_root

/-- Hurwitz modal stability criterion: for $d \ge 0$, $\gamma > 0$, and $\beta_0 < 1$, every
characteristic root of `schnakenbergModeMatrix d γ β0 m` has strictly negative real part if and
only if $0 < \det(\mathsf{A}_m)$. -/
theorem forall_schnakenbergModeMatrix_neg_re_iff {d γ β0 : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ)
    (hβ0 : β0 < 1) (m : ℕ) :
    (∀ μ : ℂ, Polynomial.aeval μ (schnakenbergModeMatrix d γ β0 m).charpoly = 0 → μ.re < 0) ↔
      0 < (schnakenbergModeMatrix d γ β0 m).det := by
  set A := schnakenbergModeMatrix d γ β0 m
  have htr : A.trace < 0 := trace_schnakenbergModeMatrix_neg hd hγ hβ0 m
  constructor
  · intro hall
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨μ, hμ, hpos⟩ := (exists_schnakenbergModeMatrix_pos_re_iff hd hγ hβ0 m).mpr hlt
      exact (hall μ hμ).not_gt hpos
    · have h0 : Polynomial.aeval (0 : ℂ) A.charpoly = 0 := by
        rw [aeval_charpoly_fin_two, heq]
        simp
      have hlt0 := hall 0 h0
      simp at hlt0
  · intro hdet μ hμ
    by_contra hge
    push Not at hge
    obtain ⟨h1, h2⟩ := charpoly_fin_two_re_im hμ
    have him : μ.im = 0 := (mul_eq_zero.mp h2).resolve_right (by linarith)
    rw [him] at h1
    nlinarith

end Dispersion

/-! ### 4. Benchmark $\gamma = 1$ instability and resonant Fredholm continuation obstruction -/

section BenchmarkAndResonance

/-- At the benchmark Schnakenberg parameters $(d, \gamma, \beta_0) = (1/40, 1, 4/5)$, wavenumber
$m = 1$ is the unique unstable mode ($\det(\mathsf{A}_m) < 0 \iff m = 1$) and every modal
determinant is nonzero ($\forall m,\, \det(\mathsf{A}_m) \ne 0$). -/
theorem schnakenberg_gamma_one_unique_unstable_mode :
    (∀ m : ℕ, (schnakenbergModeMatrix (1 / 40) 1 (4 / 5) m).det < 0 ↔ m = 1) ∧
    (∀ m : ℕ, (schnakenbergModeMatrix (1 / 40) 1 (4 / 5) m).det ≠ 0) := by
  have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
  have hsign : ∀ m : ℕ,
      (m = 0 → 0 < (schnakenbergModeMatrix (1 / 40) 1 (4 / 5) m).det) ∧
      (m = 1 → (schnakenbergModeMatrix (1 / 40) 1 (4 / 5) m).det < 0) ∧
      (2 ≤ m → 0 < (schnakenbergModeMatrix (1 / 40) 1 (4 / 5) m).det) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      rw [det_schnakenbergModeMatrix]
      norm_num
    · rintro rfl
      rw [det_schnakenbergModeMatrix]
      have hsq_lo : (9.85 : ℝ) < π ^ 2 := by nlinarith
      have hsq_hi : π ^ 2 < (9.93 : ℝ) := by nlinarith
      nlinarith
    · intro hm
      rw [det_schnakenbergModeMatrix]
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
      have hk_lo : (6.28 : ℝ) < (m : ℝ) * π := by nlinarith
      have hksq_lo : (39 : ℝ) < ((m : ℝ) * π) ^ 2 := by nlinarith
      nlinarith
  refine ⟨fun m ↦ ⟨fun hlt ↦ ?_, fun hm ↦ (hsign m).2.1 hm⟩, fun m ↦ ?_⟩
  · rcases m with _ | _ | m'
    · exfalso; exact ((hsign 0).1 rfl).not_gt hlt
    · rfl
    · exfalso; exact ((hsign (m' + 2)).2.2 (by omega)).not_gt hlt
  · rcases m with _ | _ | m'
    · exact ((hsign 0).1 rfl).ne'
    · exact ((hsign 1).2.1 rfl).ne
    · exact ((hsign (m' + 2)).2.2 (by omega)).ne'

/-- At the benchmark parameters $(d, \gamma, \beta_0) = (1/40, 1, 4/5)$, the linearized homogeneous
Neumann reaction-diffusion operator on `ODE.C2Interval 0 1 (Fin 2 → ℝ)` is continuously
invertible. -/
theorem isInvertible_neumannLinearOp_schnakenberg_gamma_one :
    (ODE.neumannLinearOp 0 1 zero_le_one 2 (schnakenbergDiff (1 / 40))
      ((1 : ℝ) • schnakenbergJacobian0 (4 / 5))).IsInvertible := by
  have hD : ∀ i : Fin 2, schnakenbergDiff (1 / 40) i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num
  exact (ODE.isInvertible_neumannLinearOp_iff zero_lt_one 2 (schnakenbergDiff (1 / 40)) hD
    ((1 : ℝ) • schnakenbergJacobian0 (4 / 5))).mpr schnakenberg_gamma_one_unique_unstable_mode.2

/-- For the benchmark parameters $(d, \beta_0) = (1/40, 4/5)$ and fundamental mode $n = 1$, there
exist two distinct positive resonant scale parameters $0 < \gamma_1 < 1 < \gamma_2$ at which
$\det(\mathsf{A}_1) = 0$. -/
theorem exists_two_resonant_gamma_schnakenberg :
    ∃ γ₁ γ₂ : ℝ, 0 < γ₁ ∧ γ₁ < 1 ∧ 1 < γ₂ ∧
      (schnakenbergModeMatrix (1 / 40) γ₁ (4 / 5) 1).det = 0 ∧
      (schnakenbergModeMatrix (1 / 40) γ₂ (4 / 5) 1).det = 0 := by
  let f : ℝ → ℝ := fun γ ↦ (schnakenbergModeMatrix (1 / 40) γ (4 / 5) 1).det
  have hf_cont : Continuous f := by
    have hEq : f = fun γ ↦
        γ ^ 2 - (2 * (4 / 5 : ℝ) - 1 - 1 / 40) * ((1 : ℕ) * π) ^ 2 * γ +
          (1 / 40 : ℝ) * ((1 : ℕ) * π) ^ 4 :=
      funext fun γ ↦ det_schnakenbergModeMatrix (1 / 40) γ (4 / 5) 1
    rw [hEq]
    fun_prop
  have hf0 : 0 < f 0 := by
    dsimp [f]
    rw [det_schnakenbergModeMatrix]
    have hpi4 : 0 < π ^ 4 := pow_pos Real.pi_pos 4
    simp only [Nat.cast_one, one_mul]
    linarith
  have hf1 : f 1 < 0 := schnakenberg_gamma_one_unique_unstable_mode.1 1 |>.mpr rfl
  have hf6 : 0 < f 6 := by
    dsimp [f]
    rw [det_schnakenbergModeMatrix]
    have hpi_lo : (3.14 : ℝ) < π := Real.pi_gt_d2
    have hpi_hi : π < (3.15 : ℝ) := Real.pi_lt_d2
    have hsq_lo : (9.85 : ℝ) < π ^ 2 := by nlinarith
    have hsq_hi : π ^ 2 < (9.93 : ℝ) := by nlinarith
    simp only [Nat.cast_one, one_mul]
    nlinarith
  obtain ⟨γ₁, hγ₁_mem, hγ₁_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hf_cont.continuousOn ⟨hf1.le, hf0.le⟩
  obtain ⟨γ₂, hγ₂_mem, hγ₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 6)
    hf_cont.continuousOn ⟨hf1.le, hf6.le⟩
  refine ⟨γ₁, γ₂, ?_, ?_, ?_, hγ₁_eq, hγ₂_eq⟩
  · exact lt_of_le_of_ne hγ₁_mem.1 fun h ↦ by subst h; linarith
  · exact lt_of_le_of_ne hγ₁_mem.2 fun h ↦ by subst h; linarith
  · exact lt_of_le_of_ne hγ₂_mem.1 fun h ↦ by subst h; linarith

/-- Explicit adjoint modal vector $\mathbf{c}^\ast = (\gamma,\, (n\pi)^2 + \gamma)$ for the
resonant $n$-th Schnakenberg mode. -/
def schnakenbergAdjointNullVec (γ : ℝ) (n : ℕ) : Fin 2 → ℝ :=
  ![γ, ((n : ℝ) * π) ^ 2 + γ]

theorem schnakenbergAdjointNullVec_def (γ : ℝ) (n : ℕ) :
    schnakenbergAdjointNullVec γ n = ![γ, ((n : ℝ) * π) ^ 2 + γ] := by rfl

@[simp, grind =]
theorem schnakenbergAdjointNullVec_zero (γ : ℝ) (n : ℕ) :
    schnakenbergAdjointNullVec γ n 0 = γ := by rfl

@[simp, grind =]
theorem schnakenbergAdjointNullVec_one (γ : ℝ) (n : ℕ) :
    schnakenbergAdjointNullVec γ n 1 = ((n : ℝ) * π) ^ 2 + γ := by rfl

/-- Whenever $\det(\mathsf{A}_n) = 0$, `schnakenbergAdjointNullVec γ n` lies in the kernel of
$\mathsf{A}_n^\top$. -/
theorem transpose_schnakenbergModeMatrix_mulVec_adjointNullVec {d γ β0 : ℝ} {n : ℕ}
    (hdet : (schnakenbergModeMatrix d γ β0 n).det = 0) :
    (schnakenbergModeMatrix d γ β0 n)ᵀ *ᵥ schnakenbergAdjointNullVec γ n = 0 := by
  rw [det_schnakenbergModeMatrix] at hdet
  ext i
  fin_cases i
  · simp [schnakenbergModeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [schnakenbergModeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith

/-- Explicit cosine-mode adjoint nullfunction $v(x) = \cos(n\pi x) \mathbf{c}^\ast$ in
`ODE.C2Interval 0 1 (Fin 2 → ℝ)`. -/
def schnakenbergAdjointMode (γ : ℝ) (n : ℕ) : ODE.C2Interval 0 1 (Fin 2 → ℝ) :=
  ODE.C2Interval.cosineMode 0 1 zero_lt_one n (schnakenbergAdjointNullVec γ n)

theorem schnakenbergAdjointMode_def (γ : ℝ) (n : ℕ) :
    schnakenbergAdjointMode γ n =
      ODE.C2Interval.cosineMode 0 1 zero_lt_one n (schnakenbergAdjointNullVec γ n) := by rfl

/-- `schnakenbergAdjointMode γ n` is nonzero whenever $\gamma \ne 0$. -/
theorem schnakenbergAdjointMode_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    schnakenbergAdjointMode γ n ≠ 0 := by
  intro h0
  have heval := congrArg (fun v : ODE.C2Interval 0 1 (Fin 2 → ℝ) ↦
    v ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ 0) h0
  simp only [schnakenbergAdjointMode_def, ODE.C2Interval.cosineMode_apply, sub_zero, mul_zero,
    zero_div, Real.cos_zero, one_smul, schnakenbergAdjointNullVec_zero, ODE.C2Interval.zero_apply,
    Pi.zero_apply] at heval
  exact hγ heval

/-- Along the resonant curve $\det(\mathsf{A}_n) = 0$, `schnakenbergAdjointMode γ n` solves the
homogeneous adjoint Neumann boundary value problem. -/
theorem neumannLinearOp_schnakenbergAdjointMode {d γ β0 : ℝ} {n : ℕ}
    (hdet : (schnakenbergModeMatrix d γ β0 n).det = 0) :
    ODE.neumannLinearOp 0 1 zero_le_one 2 (schnakenbergDiff d)
      (γ • schnakenbergJacobian0 β0)ᵀ (schnakenbergAdjointMode γ n) = (0, 0, 0) := by
  rw [schnakenbergAdjointMode_def]
  have hmul : ODE.neumannModeMatrix 0 1 2 (schnakenbergDiff d) (γ • schnakenbergJacobian0 β0)ᵀ n *ᵥ
      schnakenbergAdjointNullVec γ n = 0 := by
    rw [← ODE.neumannModeMatrix_transpose, ← schnakenbergModeMatrix_def]
    exact transpose_schnakenbergModeMatrix_mulVec_adjointNullVec hdet
  simpa only [Prod.mk_zero_zero] using
    ODE.neumannLinearOp_cosineMode_eq_zero_of_mulVec_eq_zero zero_lt_one 2
      (schnakenbergDiff d) (γ • schnakenbergJacobian0 β0)ᵀ n hmul

/-- Exact Fredholm inner product between `schnakenbergFluctuation β0 n` and
`schnakenbergAdjointMode γ n`: equals $-\beta_0 (n\pi)^2 / 2$, which is nonzero whenever
$n \ge 1$ and $\beta_0 \ne 0$. -/
theorem integral_dotProduct_schnakenbergFluctuation_adjointMode (β0 γ : ℝ) {n : ℕ} (hn : 0 < n)
    (u0 : Fin 2 → ℝ) :
    ∫ x in (0 : ℝ)..1,
        dotProduct (schnakenbergFluctuation β0 n u0 (lineEquiv1D x))
          (schnakenbergAdjointMode γ n (Set.projIcc 0 1 zero_le_one x)) =
      -(β0 * ((n : ℝ) * π) ^ 2) / 2 := by
  have hcongr :
      ∫ x in (0 : ℝ)..1,
          dotProduct (schnakenbergFluctuation β0 n u0 (lineEquiv1D x))
            (schnakenbergAdjointMode γ n (Set.projIcc 0 1 zero_le_one x)) =
        ∫ x in (0 : ℝ)..1,
          (-(β0 * ((n : ℝ) * π) ^ 2)) * Real.cos ((n : ℝ) * π * (x - 0) / (1 - 0)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [schnakenbergAdjointMode_def, ODE.C2Interval.cosineMode_apply,
      Set.projIcc_of_mem zero_le_one hx, dotProduct, Fin.sum_univ_two,
      schnakenbergFluctuation_apply_zero, schnakenbergFluctuation_apply_one,
      lineEquiv1D_apply_zero, Pi.smul_apply, smul_eq_mul, schnakenbergAdjointNullVec_zero,
      schnakenbergAdjointNullVec_one, sub_zero, div_one]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    TauCeti.integral_cos_sq_pos (a := 0) (b := 1) hn]
  ring

/-- Non-vanishing of the Fredholm pairing on `(0, 1)` when $n \ge 1$ and $\beta_0 \ne 0$. -/
theorem integral_dotProduct_schnakenbergFluctuation_adjointMode_ne_zero {β0 : ℝ} (hβ0 : β0 ≠ 0)
    (γ : ℝ) {n : ℕ} (hn : 0 < n) (u0 : Fin 2 → ℝ) :
    ∫ x in (0 : ℝ)..1,
        dotProduct (schnakenbergFluctuation β0 n u0 (lineEquiv1D x))
          (schnakenbergAdjointMode γ n (Set.projIcc 0 1 zero_le_one x)) ≠ 0 := by
  rw [integral_dotProduct_schnakenbergFluctuation_adjointMode β0 γ hn u0]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hβ0 (pow_ne_zero 2 (mul_ne_zero hn0 hpi))))
    two_ne_zero

/-- **Resonant Fredholm continuation obstruction** on the $\Lambda_n = 0$ curve: when $n \ge 1$,
$\gamma \ne 0$, $\beta_0 \ne 0$, and $\det(\mathsf{A}_n) = 0$, no `HasDerivAt` steady-state
branch `u : ℝ → ODE.C2Interval 0 1 (Fin 2 → ℝ)` anchored at `schnakenbergBaseState0 β0` can solve
the parameterized Schnakenberg Neumann BVP in a neighborhood of $\theta = 0$. -/
theorem not_exists_schnakenberg_hasDerivAt_continuation_of_det_eq_zero {d γ β0 : ℝ} {n : ℕ}
    (hn : 0 < n) (hγ : γ ≠ 0) (hβ0 : β0 ≠ 0)
    (hdet : (schnakenbergModeMatrix d γ β0 n).det = 0) :
    ¬ ∃ (u : ℝ → ODE.C2Interval 0 1 (Fin 2 → ℝ)) (u' : ODE.C2Interval 0 1 (Fin 2 → ℝ)),
      (∀ x : Set.Icc (0 : ℝ) 1, u 0 x = schnakenbergBaseState0 β0) ∧
      HasDerivAt u u' 0 ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), ODE.C2Interval.neumannBCL zero_le_one (u θ) = (0, 0)) ∧
      (∀ᶠ θ in 𝓝 (0 : ℝ), ∀ (x : Set.Icc (0 : ℝ) 1) (i : Fin 2),
        schnakenbergDiff d i * (u θ).secondDerivMap x i +
          γ * (schnakenbergHomReaction β0 (u θ x) i +
            θ * schnakenbergFluctuation β0 n (u θ x) (lineEquiv1D (x : ℝ)) i) = 0) := by
  rintro ⟨u, u', hu0, hu_deriv, hbc, hsol⟩
  have hu'_bc : ODE.C2Interval.neumannBCL zero_le_one u' = (0, 0) :=
    ((ODE.C2Interval.neumannBCL (E := Fin 2 → ℝ) zero_le_one).hasFDerivAt.comp_hasDerivAt 0
      hu_deriv).unique ((hasDerivAt_const (0 : ℝ)
        ((0, 0) : (Fin 2 → ℝ) × (Fin 2 → ℝ))).congr_of_eventuallyEq hbc)
  have hu'_pde : ∀ x : Set.Icc (0 : ℝ) 1,
      (ODE.neumannLinearOp 0 1 zero_le_one 2 (schnakenbergDiff d)
        (γ • schnakenbergJacobian0 β0) u').1 x =
        (-γ) • schnakenbergFluctuation β0 n (schnakenbergBaseState0 β0) (lineEquiv1D (x : ℝ)) := by
    intro x
    have hux : HasDerivAt (fun θ ↦ u θ x) (u' x) 0 :=
      ((ContinuousMap.evalCLM ℝ x).comp
        (ODE.C2Interval.toContinuousMapL (a := 0) (b := 1)
          (E := Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hu_deriv
    have hF_vec : HasDerivAt (fun θ ↦ schnakenbergHomReaction β0 (u θ x))
        (schnakenbergJacobian0 β0 *ᵥ u' x) 0 := by
      have hf := hasFDerivAt_schnakenbergHomReaction_baseState0 β0
      rw [← hu0 x] at hf
      exact (hf.comp_hasDerivAt 0 hux).congr_deriv rfl
    ext i
    have hdd : HasDerivAt (fun θ ↦ (u θ).secondDerivMap x i) (u'.secondDerivMap x i) 0 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (ContinuousMap.evalCLM ℝ x)).comp
          (ODE.C2Interval.secondDerivL (a := 0) (b := 1)
            (E := Fin 2 → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hu_deriv
    have hFi : HasDerivAt (fun θ ↦ schnakenbergHomReaction β0 (u θ x) i)
        ((schnakenbergJacobian0 β0 *ᵥ u' x) i) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        0 hF_vec
    have hGi : HasDerivAt
        (fun θ : ℝ ↦ θ * schnakenbergFluctuation β0 n (u θ x) (lineEquiv1D (x : ℝ)) i)
        (schnakenbergFluctuation β0 n (schnakenbergBaseState0 β0) (lineEquiv1D (x : ℝ)) i) 0 := by
      have hG_const : (fun θ : ℝ ↦
          θ * schnakenbergFluctuation β0 n (u θ x) (lineEquiv1D (x : ℝ)) i) =
          fun θ : ℝ ↦
            θ * schnakenbergFluctuation β0 n (schnakenbergBaseState0 β0)
              (lineEquiv1D (x : ℝ)) i := by
        ext θ
        fin_cases i <;> rfl
      rw [hG_const]
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const
        (schnakenbergFluctuation β0 n (schnakenbergBaseState0 β0) (lineEquiv1D (x : ℝ)) i)
    have hlhs : HasDerivAt
        (fun θ ↦ schnakenbergDiff d i * (u θ).secondDerivMap x i +
          γ * (schnakenbergHomReaction β0 (u θ x) i +
            θ * schnakenbergFluctuation β0 n (u θ x) (lineEquiv1D (x : ℝ)) i))
        (schnakenbergDiff d i * u'.secondDerivMap x i +
          γ * ((schnakenbergJacobian0 β0 *ᵥ u' x) i +
            schnakenbergFluctuation β0 n (schnakenbergBaseState0 β0)
              (lineEquiv1D (x : ℝ)) i)) 0 :=
      (hdd.const_mul (schnakenbergDiff d i)).add ((hFi.add hGi).const_mul γ)
    have hrhs : HasDerivAt
        (fun θ ↦ schnakenbergDiff d i * (u θ).secondDerivMap x i +
          γ * (schnakenbergHomReaction β0 (u θ x) i +
            θ * schnakenbergFluctuation β0 n (u θ x) (lineEquiv1D (x : ℝ)) i)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hsol.mono fun θ hθ ↦ hθ x i)
    have heq := hlhs.unique hrhs
    simp only [ODE.neumannLinearOp_fst_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    linarith
  have horth := ODE.integral_dotProduct_neumannLinearOp_eq_zero zero_lt_one (schnakenbergDiff d)
    (γ • schnakenbergJacobian0 β0) (neumannLinearOp_schnakenbergAdjointMode hdet) hu'_bc
  have hpair :
      ∫ x in (0 : ℝ)..1,
          dotProduct ((ODE.neumannLinearOp 0 1 zero_le_one 2 (schnakenbergDiff d)
            (γ • schnakenbergJacobian0 β0) u').1 (Set.projIcc 0 1 zero_le_one x))
            (schnakenbergAdjointMode γ n (Set.projIcc 0 1 zero_le_one x)) =
        (-γ) * ∫ x in (0 : ℝ)..1,
          dotProduct (schnakenbergFluctuation β0 n (schnakenbergBaseState0 β0) (lineEquiv1D x))
            (schnakenbergAdjointMode γ n (Set.projIcc 0 1 zero_le_one x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [hu'_pde (Set.projIcc 0 1 zero_le_one x), Set.projIcc_of_mem zero_le_one hx,
      smul_dotProduct, smul_eq_mul]
  rw [hpair] at horth
  exact mul_ne_zero (neg_ne_zero.mpr hγ)
    (integral_dotProduct_schnakenbergFluctuation_adjointMode_ne_zero hβ0 γ hn
      (schnakenbergBaseState0 β0)) horth

end BenchmarkAndResonance

/-! ### 5. Odd-$n$ spatial reflection symmetry ($\theta \mapsto -\theta$) -/

section ReflectionSymmetry

/-- Spatial reflection `x ↦ u(1 - x_0)` on `EuclideanSpace ℝ (Fin 1)`. -/
def spatialReflect1D {Ns : ℕ} (u : EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ))
    (x : EuclideanSpace ℝ (Fin 1)) : Fin Ns → ℝ :=
  u (lineEquiv1D (1 - x 0))

theorem spatialReflect1D_def {Ns : ℕ} (u : EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ))
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialReflect1D u x = u (lineEquiv1D (1 - x 0)) := by rfl

@[simp, grind =]
theorem spatialReflect1D_apply {Ns : ℕ} (u : EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ))
    (x : EuclideanSpace ℝ (Fin 1)) (i : Fin Ns) :
    spatialReflect1D u x i = u (lineEquiv1D (1 - x 0)) i := by rfl

@[simp]
theorem spatialReflect1D_involutive {Ns : ℕ} (u : EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ)) :
    spatialReflect1D (spatialReflect1D u) = u := by
  ext x i
  simp only [spatialReflect1D_apply, lineEquiv1D_apply_zero, sub_sub_cancel,
    lineEquiv1D_apply_symm_eq]

private lemma deriv_comp_one_sub (g : ℝ → ℝ) (z : ℝ) :
    deriv (fun y : ℝ ↦ g (1 - y)) z = -deriv g (1 - z) := by
  by_cases hd : DifferentiableAt ℝ g (1 - z)
  · have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
    have h := hd.hasDerivAt.comp z hsub
    simpa [Function.comp_def] using h.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ g (1 - y)) z := by
      intro h'
      apply hd
      have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ 1 - y) (1 - z) :=
        differentiableAt_id.const_sub (1 : ℝ)
      have h'' : DifferentiableAt ℝ (fun y : ℝ ↦ g (1 - y)) (1 - (1 - z)) := by
        rwa [sub_sub_cancel]
      have hcomp := h''.comp (1 - z) h1
      simpa [Function.comp_def, sub_sub_cancel] using hcomp
    rw [deriv_zero_of_not_differentiableAt hd', deriv_zero_of_not_differentiableAt hd, neg_zero]

private lemma iteratedDeriv_two_comp_one_sub (g : ℝ → ℝ) (s : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ g (1 - y)) s = iteratedDeriv 2 g (1 - s) := by
  have hneg : (fun z : ℝ ↦ -deriv g (1 - z)) = -(fun z : ℝ ↦ deriv g (1 - z)) := rfl
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun y : ℝ ↦ g (1 - y)) =
      fun z : ℝ ↦ -deriv g (1 - z) from funext (deriv_comp_one_sub g),
    hneg, deriv.neg, deriv_comp_one_sub (deriv g) s, neg_neg]
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma isParameterizedSteadyState_schnakenberg_reflect_odd_imp {d γ β0 θ : ℝ} {n : ℕ}
    (hn : Odd n) {u : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ)}
    (hu : IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (schnakenbergDiff d) γ (schnakenbergHomReaction β0) (schnakenbergFluctuation β0 n) θ u) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (schnakenbergDiff d) γ (schnakenbergHomReaction β0) (schnakenbergFluctuation β0 n) (-θ)
      (spatialReflect1D u) := by
  have hu_eq : u = fun x ↦ u (lineEquiv1D (x 0)) :=
    funext fun x ↦ by rw [lineEquiv1D_apply_symm_eq]
  rw [hu_eq] at hu
  obtain ⟨hreg, hpde, hbc⟩ := (isParameterizedSteadyState_intervalDomain_iff (schnakenbergDiff d)
    γ (schnakenbergHomReaction β0) (schnakenbergFluctuation β0 n) θ
    (fun s ↦ u (lineEquiv1D s))).mp hu
  have hrefl_eq : spatialReflect1D u = fun x ↦ u (lineEquiv1D (1 - x 0)) :=
    funext (spatialReflect1D_def u)
  rw [hrefl_eq]
  refine (isParameterizedSteadyState_intervalDomain_iff (schnakenbergDiff d) γ
    (schnakenbergHomReaction β0) (schnakenbergFluctuation β0 n) (-θ)
    (fun s ↦ u (lineEquiv1D (1 - s)))).mpr ⟨fun i ↦ ?_, fun s hs i ↦ ?_, fun i ↦ ?_⟩
  · exact (hreg i).comp (contDiff_const.sub contDiff_id).contDiffOn
      fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcos : Real.cos ((n : ℝ) * π * (1 - s)) = -Real.cos ((n : ℝ) * π * s) := by
      rw [show (n : ℝ) * π * (1 - s) = (n : ℝ) * π - (n : ℝ) * π * s by ring, Real.cos_sub,
        Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hn.neg_one_pow]
      ring
    have hG : (-θ) * schnakenbergFluctuation β0 n (u (lineEquiv1D (1 - s))) (lineEquiv1D s) i =
        θ * schnakenbergFluctuation β0 n (u (lineEquiv1D (1 - s))) (lineEquiv1D (1 - s)) i := by
      fin_cases i <;> simp [hcos]
    rw [iteratedDeriv_two_comp_one_sub (fun y ↦ u (lineEquiv1D y) i) s, hG]
    exact hpde (1 - s) hs' i
  · obtain ⟨hd0, h0, hd1, h1⟩ := hbc i
    have hd_at0 : DifferentiableAt ℝ (fun y : ℝ ↦ u (lineEquiv1D (1 - y)) i) 0 := by
      have h1_sub : DifferentiableAt ℝ (fun y : ℝ ↦ 1 - y) 0 :=
        (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
      exact DifferentiableAt.comp (g := fun z : ℝ ↦ u (lineEquiv1D z) i) 0
        (by simpa using hd1) h1_sub
    have hd_at1 : DifferentiableAt ℝ (fun y : ℝ ↦ u (lineEquiv1D (1 - y)) i) 1 := by
      have h1_sub : DifferentiableAt ℝ (fun y : ℝ ↦ 1 - y) 1 :=
        (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
      exact DifferentiableAt.comp (g := fun z : ℝ ↦ u (lineEquiv1D z) i) 1
        (by simpa using hd0) h1_sub
    refine ⟨hd_at0, ?_, hd_at1, ?_⟩
    · rw [deriv_comp_one_sub (fun z ↦ u (lineEquiv1D z) i) 0, sub_zero, h1, neg_zero]
    · rw [deriv_comp_one_sub (fun z ↦ u (lineEquiv1D z) i) 1, sub_self, h0, neg_zero]

/-- **Odd-$n$ spatial reflection symmetry**: for odd $n$, reflecting space via `spatialReflect1D`
maps steady states of the parameterized Schnakenberg system at amplitude $\theta$ bijectively onto
steady states at inverted amplitude $-\theta$. -/
theorem isParameterizedSteadyState_schnakenberg_reflect_odd {d γ β0 θ : ℝ} {n : ℕ} (hn : Odd n)
    (u : EuclideanSpace ℝ (Fin 1) → (Fin 2 → ℝ)) :
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (schnakenbergDiff d) γ (schnakenbergHomReaction β0) (schnakenbergFluctuation β0 n) (-θ)
      (spatialReflect1D u) ↔
    IsParameterizedSteadyState (TauCeti.PDE.intervalDomain 0 1) outwardNormal1D
      (schnakenbergDiff d) γ (schnakenbergHomReaction β0) (schnakenbergFluctuation β0 n) θ u := by
  refine ⟨fun h ↦ ?_, isParameterizedSteadyState_schnakenberg_reflect_odd_imp hn⟩
  simpa only [neg_neg, spatialReflect1D_involutive] using
    isParameterizedSteadyState_schnakenberg_reflect_odd_imp hn h

/-- Spatial reflection preserves the image set of every species component over `[0, 1]`. -/
theorem image_spatialReflect1D_Icc {Ns : ℕ} (u : EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ))
    (i : Fin Ns) :
    (fun s : ℝ ↦ spatialReflect1D u (lineEquiv1D s) i) '' Icc 0 1 =
      (fun s : ℝ ↦ u (lineEquiv1D s) i) '' Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp⟩

/-- Spatial reflection preserves the bifurcation diagram observable
$\sup_{x \in [0, 1]} u(x)_0$, explaining the mirror symmetry across $\theta \mapsto -\theta$ for
odd $n$. -/
theorem sSup_spatialReflect1D_Icc {Ns : ℕ} (u : EuclideanSpace ℝ (Fin 1) → (Fin Ns → ℝ))
    (i : Fin Ns) :
    sSup ((fun s : ℝ ↦ spatialReflect1D u (lineEquiv1D s) i) '' Icc 0 1) =
      sSup ((fun s : ℝ ↦ u (lineEquiv1D s) i) '' Icc 0 1) := by
  rw [image_spatialReflect1D_Icc]

end ReflectionSymmetry

end Papers.arxiv_2301_08373
