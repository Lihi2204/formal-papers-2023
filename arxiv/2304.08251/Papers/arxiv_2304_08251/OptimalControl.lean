module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08251.Defs
public import PaperLib.Optimization.Control.TrajectoryCompactness
public import PaperLib.Optimization.Control.MayerValueFunction

/-!
# Control-Affine Structure, Hamiltonian, and Adjoint System for the HIV/AIDS Model

This module formalizes Section 6 and the Hamiltonian / adjoint / pointwise-projection components
of Section 8 of `arXiv:2304.08251v1` (*Stability analysis and optimal control of an HIV/AIDS
epidemic model* by Nouar Chorfi, Salem Abdelmalek, and Samir Bendoukha). Section 7 (Carathéodory
well-posedness, Fleming–Rishel conditions (C1)–(C4), and Lemma 2 existence of an optimal control)
is formalized in `Papers.arxiv_2304_08251.OptimalControlExistence`, and the full nonlinear
Pontryagin Maximum Principle necessary conditions for Theorem 6 are completed in
`Papers.arxiv_2304_08251.OptimalControlPMP`.

* **Section 6 (`\label{4}`–`\label{4.3}`, L689–737)**: Control-affine decomposition of the
  three-control HIV/AIDS system (4) into the uncontrolled drift `controlledDriftF0` and the three
  control-channel vector fields `controlledChannelF`, together with the invariant compact
  population strip `invariantPopStrip` and the globally continuous clamped extension
  `clampedControlledHivField`.
* **Section 8 (Theorem 6, `\label{5}`–`\label{5.3}`, L807–874)**: Explicit expansion of the
  Pontryagin Hamiltonian $H$ (`controlHamiltonian_eq`), derivation of the adjoint differential
  equations (5.01) as the negative state gradient $-\nabla_x H$
  (`hasDerivAt_controlHamiltonian_coord_zero` through `_three` and
  `hasGradientAt_controlHamiltonian_state_eq_neg_adjointVectorField`), existence and uniqueness of
  the adjoint solution satisfying the transversality condition (5.02) $\lambda(T) = 0$
  (`existsUnique_adjoint_solution`), and the explicit projected optimality characterization
  (5.1)–(5.3) (`optimal_control_characterization_iff` and `optimal_control_pontryagin_system`).

## Main results

* `Papers.arxiv_2304_08251.controlledHivField_eq_controlAffine`
* `Papers.arxiv_2304_08251.clampedControlledHivField_eq_on_invariantPopStrip`
* `Papers.arxiv_2304_08251.controlHamiltonian_eq` (equation (5))
* `Papers.arxiv_2304_08251.hasGradientAt_controlHamiltonian_state_eq_neg_adjointVectorField`
* `Papers.arxiv_2304_08251.existsUnique_adjoint_solution` (equations (5.01)–(5.02))
* `Papers.arxiv_2304_08251.optimal_control_characterization_iff`
  (Theorem 6, equations (5.1)–(5.3))
* `Papers.arxiv_2304_08251.optimal_control_pontryagin_system` (Theorem 6, pointwise system)
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_08251

/-! ### Section 6: Control-Affine Decomposition and Invariant Population Strip -/

/-- Uncontrolled drift vector field $F_0(x)$ of the controlled HIV/AIDS system (4) obtained by
setting $u_1 = u_2 = u_3 = 0$ (`Corr_paper_ODE.tex:697-708, 782-785`). -/
noncomputable def controlledDriftF0 (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let β0 := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x
  hivState
    (Q₀ - β0 * x 0 - μ * x 0)
    (β0 * x 0 - (μ + δ) * x 1)
    (-(δ + μ) * x 2)
    (δ * x 1 + δ * x 2 - (α + μ) * x 3)

theorem controlledDriftF0_def (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ x =
      hivState
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0 - μ * x 0)
        (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0 - (μ + δ) * x 1)
        (-(δ + μ) * x 2)
        (δ * x 1 + δ * x 2 - (α + μ) * x 3) := by rfl

/-- Control-channel vector fields $F_k(x)$ ($k \in \{0, 1, 2\}$) for $u_1, u_2, u_3$ in the
control-affine representation $F(x, u) = F_0(x) + \sum_{k=0}^2 u_k F_k(x)$ of system (4)
(`Corr_paper_ODE.tex:697-708, 782-785`). -/
noncomputable def controlledChannelF (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ)
    (k : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let β0 := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x
  ![hivState (β0 * x 0) (-β0 * x 0) 0 0,
    hivState 0 (-θ * x 1) (θ * x 1) 0,
    hivState 0 0 (-π * x 2) (π * x 2)] k

theorem controlledChannelF_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ)
    (k : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k x =
      ![hivState (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0)
          (-infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0) 0 0,
        hivState 0 (-θ * x 1) (θ * x 1) 0,
        hivState 0 0 (-π * x 2) (π * x 2)] k := by rfl

@[simp]
theorem controlledChannelF_zero (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 0 x =
      hivState (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0)
        (-infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0) 0 0 := by rfl

@[simp]
theorem controlledChannelF_one (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 1 x =
      hivState 0 (-θ * x 1) (θ * x 1) 0 := by rfl

@[simp]
theorem controlledChannelF_two (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 2 x =
      hivState 0 0 (-π * x 2) (π * x 2) := by rfl

/-- **Control-affine decomposition of the controlled HIV/AIDS system (4)**
(`Corr_paper_ODE.tex:697-708, 782-785`). -/
theorem controlledHivField_eq_controlAffine (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u =
      controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ x +
        ∑ k : Fin 3, u k • controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k x := by
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;>
    simp [controlledHivField_def, controlledDriftF0_def] <;> ring

/-- Invariant compact population strip
$\Omega_{[N_{\min}, N_{\max}]} = \{x \in [0, N_{\max}]^4 \mid N_{\min} \le N(x) \le N_{\max}\}$
bounding non-negative trajectories away from $N = 0$. -/
def invariantPopStrip (N_min N_max : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x ∈ ODE.boxCube (Fin 4) 0 N_max | N_min ≤ totalPop x ∧ totalPop x ≤ N_max}

theorem invariantPopStrip_def (N_min N_max : ℝ) :
    invariantPopStrip N_min N_max =
      {x ∈ ODE.boxCube (Fin 4) 0 N_max | N_min ≤ totalPop x ∧ totalPop x ≤ N_max} := by rfl

@[simp]
theorem mem_invariantPopStrip_iff {N_min N_max : ℝ} {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ invariantPopStrip N_min N_max ↔
      (∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ N_max) ∧ N_min ≤ totalPop x ∧ totalPop x ≤ N_max := by
  simp [invariantPopStrip, ODE.mem_boxCube_iff]

private noncomputable def coordCLM (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))

private lemma coordCLM_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordCLM i x = x i := rfl

private lemma hasFDerivAt_coord (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma hasFDerivAt_totalPop (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt totalPop (coordCLM 0 + coordCLM 1 + coordCLM 2 + coordCLM 3) x := by
  have h : totalPop = fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 + y 1 + y 2 + y 3 :=
    funext totalPop_def
  rw [h]
  exact (((hasFDerivAt_coord 0 x).add (hasFDerivAt_coord 1 x)).add
    (hasFDerivAt_coord 2 x)).add (hasFDerivAt_coord 3 x)

theorem continuous_totalPop : Continuous totalPop := by
  have h : totalPop = fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 + x 1 + x 2 + x 3 :=
    funext totalPop_def
  rw [h]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 := (coordCLM 0).continuous
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 := (coordCLM 1).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2 := (coordCLM 2).continuous
  have h3 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3 := (coordCLM 3).continuous
  fun_prop

theorem continuous_weightedInfectious (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) :
    Continuous (weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃) := by
  have h : weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ =
      fun x : EuclideanSpace ℝ (Fin 4) ↦ β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3 :=
    funext (weightedInfectious_def β₁ β₂ β₃ c₁ c₂ c₃)
  rw [h]
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 := (coordCLM 1).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 2 := (coordCLM 2).continuous
  have h3 : Continuous fun x : EuclideanSpace ℝ (Fin 4) ↦ x 3 := (coordCLM 3).continuous
  fun_prop

theorem isClosed_invariantPopStrip (N_min N_max : ℝ) :
    IsClosed (invariantPopStrip N_min N_max) :=
  (ODE.isClosed_boxCube (Fin 4) 0 N_max).inter
    ((isClosed_le continuous_const continuous_totalPop).inter
      (isClosed_le continuous_totalPop continuous_const))

theorem isCompact_invariantPopStrip (N_min N_max : ℝ) :
    IsCompact (invariantPopStrip N_min N_max) := by
  have hsub : invariantPopStrip N_min N_max ⊆ Metric.closedBall 0 (2 * max 0 N_max) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM : 0 ≤ 2 * max 0 N_max := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hM, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have h0 := (hx.1 0).1; have h0' := (hx.1 0).2.trans (le_max_right 0 N_max)
    have h1 := (hx.1 1).1; have h1' := (hx.1 1).2.trans (le_max_right 0 N_max)
    have h2 := (hx.1 2).1; have h2' := (hx.1 2).2.trans (le_max_right 0 N_max)
    have h3 := (hx.1 3).1; have h3' := (hx.1 3).2.trans (le_max_right 0 N_max)
    nlinarith
  exact (isCompact_closedBall 0 (2 * max 0 N_max)).of_isClosed_subset
    (isClosed_invariantPopStrip N_min N_max) hsub

theorem convex_invariantPopStrip (N_min N_max : ℝ) :
    Convex ℝ (invariantPopStrip N_min N_max) := by
  intro x hx y hy a b ha hb hab
  have hlin : totalPop (a • x + b • y) = a * totalPop x + b * totalPop y := by
    simp only [totalPop_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨ODE.convex_boxCube (Fin 4) 0 N_max hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · rw [hlin]
    have h1 : a * N_min ≤ a * totalPop x := mul_le_mul_of_nonneg_left hx.2.1 ha
    have h2 : b * N_min ≤ b * totalPop y := mul_le_mul_of_nonneg_left hy.2.1 hb
    calc N_min = (a + b) * N_min := by rw [hab, one_mul]
      _ = a * N_min + b * N_min := by ring
      _ ≤ a * totalPop x + b * totalPop y := add_le_add h1 h2
  · rw [hlin]
    have h1 : a * totalPop x ≤ a * N_max := mul_le_mul_of_nonneg_left hx.2.2 ha
    have h2 : b * totalPop y ≤ b * N_max := mul_le_mul_of_nonneg_left hy.2.2 hb
    calc a * totalPop x + b * totalPop y
      _ ≤ a * N_max + b * N_max := add_le_add h1 h2
      _ = (a + b) * N_max := by ring
      _ = N_max := by rw [hab, one_mul]

theorem totalPop_pos_of_mem_invariantPopStrip {N_min N_max : ℝ} (hN_min : 0 < N_min)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) :
    0 < totalPop x :=
  lt_of_lt_of_le hN_min hx.2.1

/-- State clamped to the nonnegative cube $[0, \max(0, N_{\max})]^4$. -/
noncomputable def clampPopState (N_max : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  ODE.clampCube (le_max_left (0 : ℝ) N_max) x

theorem clampPopState_eq_self {N_min N_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) :
    clampPopState N_max x = x := by
  apply ODE.clampCube_eq_self
  intro i
  exact ⟨(hx.1 i).1, (hx.1 i).2.trans (le_max_right 0 N_max)⟩

theorem continuous_clampPopState (N_max : ℝ) : Continuous (clampPopState N_max) :=
  ODE.continuous_clampCube (le_max_left (0 : ℝ) N_max)

/-- Clamped baseline force of infection replacing $x$ by `clampPopState N_max x` and $N(x)$ by
$\max(N_{\min}, N(\mathrm{clampPopState}\ N_{\max}\ x))$. -/
noncomputable def clampedInfectionForce0 (β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let y := clampPopState N_max x
  weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y / max N_min (totalPop y)

theorem clampedInfectionForce0_eq_on_invariantPopStrip
    (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) {N_min N_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) :
    clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x =
      infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x := by
  dsimp only [clampedInfectionForce0]
  rw [clampPopState_eq_self hx, max_eq_right hx.2.1, infectionForce_apply,
    weightedInfectious_apply, sub_zero, one_mul]

theorem continuous_clampedInfectionForce0 (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) {N_min : ℝ}
    (hN_min : 0 < N_min) (N_max : ℝ) :
    Continuous (clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max) := by
  unfold clampedInfectionForce0
  refine Continuous.div ?_ ?_ ?_
  · exact (continuous_weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃).comp (continuous_clampPopState N_max)
  · exact continuous_const.max (continuous_totalPop.comp (continuous_clampPopState N_max))
  · intro x
    exact ne_of_gt (lt_of_lt_of_le hN_min (le_max_left _ _))

/-- Globally continuous clamped drift vector field agreeing with `controlledDriftF0` on
`invariantPopStrip N_min N_max`. -/
noncomputable def clampedControlledDriftF0 (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ N_min N_max : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let y := clampPopState N_max x
  let β0 := clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x
  hivState
    (Q₀ - β0 * y 0 - μ * y 0)
    (β0 * y 0 - (μ + δ) * y 1)
    (-(δ + μ) * y 2)
    (δ * y 1 + δ * y 2 - (α + μ) * y 3)

/-- Globally continuous clamped control-channel vector fields agreeing with `controlledChannelF` on
`invariantPopStrip N_min N_max`. -/
noncomputable def clampedControlledChannelF (β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max : ℝ)
    (k : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let y := clampPopState N_max x
  let β0 := clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x
  ![hivState (β0 * y 0) (-β0 * y 0) 0 0,
    hivState 0 (-θ * y 1) (θ * y 1) 0,
    hivState 0 0 (-π * y 2) (π * y 2)] k

/-- Globally continuous and globally Lipschitz clamped controlled HIV/AIDS vector field agreeing
with `controlledHivField` on `invariantPopStrip N_min N_max`. -/
noncomputable def clampedControlledHivField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ N_min N_max x +
    ∑ k : Fin 3, u k • clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max k x

theorem clampedControlledDriftF0_eq_on_invariantPopStrip
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ : ℝ) {N_min N_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) :
    clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ N_min N_max x =
      controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ x := by
  simp [clampedControlledDriftF0, controlledDriftF0, clampPopState_eq_self hx,
    clampedInfectionForce0_eq_on_invariantPopStrip _ _ _ _ _ _ hx]

theorem clampedControlledChannelF_eq_on_invariantPopStrip
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ) {N_min N_max : ℝ} (k : Fin 3)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) :
    clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max k x =
      controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k x := by
  simp [clampedControlledChannelF, controlledChannelF, clampPopState_eq_self hx,
    clampedInfectionForce0_eq_on_invariantPopStrip _ _ _ _ _ _ hx]

/-- On `invariantPopStrip N_min N_max`, `clampedControlledHivField` coincides identically with
`controlledHivField`. -/
theorem clampedControlledHivField_eq_on_invariantPopStrip
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {N_min N_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) (u : Fin 3 → ℝ) :
    clampedControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u =
      controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u := by
  rw [clampedControlledHivField, controlledHivField_eq_controlAffine,
    clampedControlledDriftF0_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ hx]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ k hx]

private lemma continuous_hivState :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, p.2.2.2] :=
    funext fun p ↦ hivState_def p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

theorem continuous_clampedControlledDriftF0 (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ : ℝ)
    {N_min : ℝ} (hN_min : 0 < N_min) (N_max : ℝ) :
    Continuous (clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ N_min N_max) := by
  have hy := continuous_clampPopState N_max
  have hβ := continuous_clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ hN_min N_max
  have h0 : Continuous (fun x ↦ clampPopState N_max x 0) := (coordCLM 0).continuous.comp hy
  have h1 : Continuous (fun x ↦ clampPopState N_max x 1) := (coordCLM 1).continuous.comp hy
  have h2 : Continuous (fun x ↦ clampPopState N_max x 2) := (coordCLM 2).continuous.comp hy
  have h3 : Continuous (fun x ↦ clampPopState N_max x 3) := (coordCLM 3).continuous.comp hy
  change Continuous (fun x ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Q₀ - clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * clampPopState N_max x 0 -
      μ * clampPopState N_max x 0,
     clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * clampPopState N_max x 0 -
      (μ + δ) * clampPopState N_max x 1,
     -(δ + μ) * clampPopState N_max x 2,
     δ * clampPopState N_max x 1 + δ * clampPopState N_max x 2 -
      (α + μ) * clampPopState N_max x 3))
  exact continuous_hivState.comp (by fun_prop)

theorem continuous_clampedControlledChannelF (β₁ β₂ β₃ c₁ c₂ c₃ θ π : ℝ)
    {N_min : ℝ} (hN_min : 0 < N_min) (N_max : ℝ) (k : Fin 3) :
    Continuous (clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max k) := by
  have hy := continuous_clampPopState N_max
  have hβ := continuous_clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ hN_min N_max
  have h0 : Continuous (fun x ↦ clampPopState N_max x 0) := (coordCLM 0).continuous.comp hy
  have h1 : Continuous (fun x ↦ clampPopState N_max x 1) := (coordCLM 1).continuous.comp hy
  have h2 : Continuous (fun x ↦ clampPopState N_max x 2) := (coordCLM 2).continuous.comp hy
  fin_cases k
  · change Continuous (fun x ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
      (clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * clampPopState N_max x 0,
       -clampedInfectionForce0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * clampPopState N_max x 0, 0, 0))
    exact continuous_hivState.comp (by fun_prop)
  · change Continuous (fun x ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0, -θ * clampPopState N_max x 1, θ * clampPopState N_max x 1, 0))
    exact continuous_hivState.comp (by fun_prop)
  · change Continuous (fun x ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0, 0, -π * clampPopState N_max x 2, π * clampPopState N_max x 2))
    exact continuous_hivState.comp (by fun_prop)

/-! ### Section 8: Pontryagin Hamiltonian, Adjoint System, and Projected Optimality (Theorem 6) -/

/-- Explicit expansion of the Pontryagin Hamiltonian $H(x, \lambda, u)$ in equation (5)
(`Corr_paper_ODE.tex:819-825`). -/
theorem controlHamiltonian_eq (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ x lam u =
      a * x 1 + b₁ * (u 0) ^ 2 + b₂ * (u 1) ^ 2 + b₃ * (u 2) ^ 2 +
        lam 0 * (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 - μ * x 0) +
        lam 1 * (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x * x 0 -
          (u 1 * θ + μ + δ) * x 1) +
        lam 2 * (u 1 * θ * x 1 - (δ + μ + u 2 * π) * x 2) +
        lam 3 * (δ * x 1 + δ * x 2 + u 2 * π * x 2 - (α + μ) * x 3) := by
  simp only [controlHamiltonian_def, Dynamics.pontryaginHamiltonian_apply,
    controlRunningCost_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_four, controlledHivField_apply_zero, controlledHivField_apply_one,
    controlledHivField_apply_two, controlledHivField_apply_three]
  ring

private lemma hasFDerivAt_infectionForce_mul_coord_zero
    (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0)
      ((infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 / totalPop x) • coordCLM 0 +
        (((1 - u₁) * β₁ * c₁ * x 0 -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0) / totalPop x) • coordCLM 1 +
        (((1 - u₁) * β₂ * c₂ * x 0 -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0) / totalPop x) • coordCLM 2 +
        (((1 - u₁) * β₃ * c₃ * x 0 -
          infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0) / totalPop x) • coordCLM 3)
      x := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    ((1 - u₁) * β₁ * c₁) • coordCLM 1 + ((1 - u₁) * β₂ * c₂) • coordCLM 2 +
      ((1 - u₁) * β₃ * c₃) • coordCLM 3
  have hL : HasFDerivAt L L x := L.hasFDerivAt
  have hinv := (hasDerivAt_inv hN).comp_hasFDerivAt x (hasFDerivAt_totalPop x)
  have hdiv := (hasFDerivAt_coord 0 x).mul hinv
  have hmul := hL.mul hdiv
  refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.mul_apply, Function.comp_apply, L, add_apply, smul_apply,
      coordCLM_apply, smul_eq_mul, infectionForce_apply, div_eq_mul_inv]
    ring
  · ext v
    simp only [Function.comp_apply, Pi.mul_apply, L, add_apply, smul_apply,
      coordCLM_apply, smul_eq_mul, infectionForce_apply,
      sq, mul_inv_rev, div_eq_mul_inv]
    ring

private lemma hasFDerivAt_controlHamiltonian_state
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasFDerivAt
      (fun y ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ y lam u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))
        (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u))
      x := by
  have hinf := hasFDerivAt_infectionForce_mul_coord_zero β₁ β₂ β₃ c₁ c₂ c₃ (u 0) hN
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have h2 := hasFDerivAt_coord 2 x
  have h3 := hasFDerivAt_coord 3 x
  have hcost : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        a * y 1 + b₁ * (u 0) ^ 2 + b₂ * (u 1) ^ 2 + b₃ * (u 2) ^ 2)
      (a • coordCLM 1 + 0 + 0 + 0) x :=
    (((h1.const_mul a).add (hasFDerivAt_const _ x)).add
      (hasFDerivAt_const _ x)).add (hasFDerivAt_const _ x)
  have hterm0 := (((hasFDerivAt_const Q₀ x).sub hinf).sub (h0.const_mul μ)).const_mul (lam 0)
  have hterm1 := (hinf.sub (h1.const_mul (u 1 * θ + μ + δ))).const_mul (lam 1)
  have hterm2 := ((h1.const_mul (u 1 * θ)).sub
    (h2.const_mul (δ + μ + u 2 * π))).const_mul (lam 2)
  have hterm3 := ((((h1.const_mul δ).add (h2.const_mul δ)).add
    (h2.const_mul (u 2 * π))).sub (h3.const_mul (α + μ))).const_mul (lam 3)
  have htot := (((hcost.add hterm0).add hterm1).add hterm2).add hterm3
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · dsimp only [Pi.add_apply, Pi.sub_apply]
    exact controlHamiltonian_eq Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ y lam u
  · ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply,
      coordCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_four,
      PiLp.neg_apply, adjointVectorField_apply_zero, adjointVectorField_apply_one,
      adjointVectorField_apply_two, adjointVectorField_apply_three]
    ring

/-- **State gradient of the Pontryagin Hamiltonian equals the negative adjoint vector field**
$-\nabla_x H(x, \lambda, u) = \mathrm{adjointVectorField}(x, \lambda, u)$
(equation (5.01), `Corr_paper_ODE.tex:838-854`). -/
theorem hasGradientAt_controlHamiltonian_state_eq_neg_adjointVectorField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasGradientAt
      (fun y ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ y lam u)
      (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u) x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_controlHamiltonian_state Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hN lam u)

private lemma hasDerivAt_line_at_coord (x e : EuclideanSpace ℝ (Fin 4)) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + (s - c) • e) e c := by
  simpa only [one_smul] using (((hasDerivAt_id' c).sub_const c).smul_const e).const_add x

private lemma hasDerivAt_controlHamiltonian_line
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam e : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) (c : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
        (x + (s - c) • e) lam u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 4))
        (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u) e) c := by
  have hpt : x + (c - c) • e = x := by simp
  have hf := hasFDerivAt_controlHamiltonian_state
    Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ (hpt.symm ▸ hN) lam u
  have hcomp := hf.comp_hasDerivAt c (hasDerivAt_line_at_coord x e c)
  rwa [hpt] at hcomp

/-- Partial derivative $\partial H / \partial S = -d\lambda_S / dt$ of the Pontryagin Hamiltonian
with respect to $S = x_0$ (equation (5.01), line 1, `Corr_paper_ODE.tex:840-841`). -/
theorem hasDerivAt_controlHamiltonian_coord_zero
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasDerivAt
      (fun S ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
        (hivState S (x 1) (x 2) (x 3)) lam u)
      (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 0) (x 0) := by
  have hline : ∀ S : ℝ, hivState S (x 1) (x 2) (x 3) =
      x + (S - x 0) • hivState 1 0 0 0 := by
    intro S; ext i; fin_cases i <;> simp
  simp_rw [hline]
  convert hasDerivAt_controlHamiltonian_line
    Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hN lam (hivState 1 0 0 0) u (x 0) using 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]

/-- Partial derivative $\partial H / \partial I_1 = -d\lambda_{I_1} / dt$ of the Pontryagin
Hamiltonian with respect to $I_1 = x_1$ (equation (5.01), line 2, `Corr_paper_ODE.tex:842-845`). -/
theorem hasDerivAt_controlHamiltonian_coord_one
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasDerivAt
      (fun I₁ ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
        (hivState (x 0) I₁ (x 2) (x 3)) lam u)
      (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 1) (x 1) := by
  have hline : ∀ I₁ : ℝ, hivState (x 0) I₁ (x 2) (x 3) =
      x + (I₁ - x 1) • hivState 0 1 0 0 := by
    intro I₁; ext i; fin_cases i <;> simp
  simp_rw [hline]
  convert hasDerivAt_controlHamiltonian_line
    Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hN lam (hivState 0 1 0 0) u (x 1) using 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]

/-- Partial derivative $\partial H / \partial I_2 = -d\lambda_{I_2} / dt$ of the Pontryagin
Hamiltonian with respect to $I_2 = x_2$ (equation (5.01), line 3, `Corr_paper_ODE.tex:846-849`). -/
theorem hasDerivAt_controlHamiltonian_coord_two
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasDerivAt
      (fun I₂ ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
        (hivState (x 0) (x 1) I₂ (x 3)) lam u)
      (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 2) (x 2) := by
  have hline : ∀ I₂ : ℝ, hivState (x 0) (x 1) I₂ (x 3) =
      x + (I₂ - x 2) • hivState 0 0 1 0 := by
    intro I₂; ext i; fin_cases i <;> simp
  simp_rw [hline]
  convert hasDerivAt_controlHamiltonian_line
    Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hN lam (hivState 0 0 1 0) u (x 2) using 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]

/-- Partial derivative $\partial H / \partial A = -d\lambda_A / dt$ of the Pontryagin Hamiltonian
with respect to $A = x_3$ (equation (5.01), line 4, `Corr_paper_ODE.tex:850-853`). -/
theorem hasDerivAt_controlHamiltonian_coord_three
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hN : totalPop x ≠ 0)
    (lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasDerivAt
      (fun A ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
        (hivState (x 0) (x 1) (x 2) A) lam u)
      (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u 3) (x 3) := by
  have hline : ∀ A : ℝ, hivState (x 0) (x 1) (x 2) A =
      x + (A - x 3) • hivState 0 0 0 1 := by
    intro A; ext i; fin_cases i <;> simp
  simp_rw [hline]
  convert hasDerivAt_controlHamiltonian_line
    Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hN lam (hivState 0 0 0 1) u (x 3) using 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]

private noncomputable def adjointInfectionVec (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let β0 := infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x
  let N := totalPop x
  hivState
    (β0 - β0 * x 0 / N)
    ((β₁ * c₁ * x 0 - β0 * x 0) / N)
    ((β₂ * c₂ * x 0 - β0 * x 0) / N)
    ((β₃ * c₃ * x 0 - β0 * x 0) / N)

private noncomputable def adjointLinearCLM (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (1 - u 0) • (coordCLM 0 - coordCLM 1).smulRight (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ x) +
    u 1 • (coordCLM 1 - coordCLM 2).smulRight (hivState 0 θ 0 0) +
    u 2 • (coordCLM 2 - coordCLM 3).smulRight (hivState 0 0 π 0) +
    ((coordCLM 0).smulRight (hivState μ 0 0 0) +
      (coordCLM 1).smulRight (hivState 0 (μ + δ) 0 0) +
      (coordCLM 2).smulRight (hivState 0 0 (δ + μ) 0) +
      (coordCLM 3).smulRight (hivState 0 (-δ) (-δ) (α + μ)))

private lemma adjointVectorField_eq_linear_add_const (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a x lam u =
      adjointLinearCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u lam + hivState 0 (-a) 0 0 := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      adjointVectorField_apply_zero, adjointVectorField_apply_one,
      adjointVectorField_apply_two, adjointVectorField_apply_three,
      adjointLinearCLM, adjointInfectionVec, PiLp.add_apply,
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply,
      coordCLM_apply, PiLp.smul_apply, smul_eq_mul,
      hivState_apply_zero, hivState_apply_one, hivState_apply_two, hivState_apply_three,
      infectionForce_apply, sub_zero, one_mul, div_eq_mul_inv] <;>
    ring

private lemma continuousOn_adjointInfectionVec (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx : ContinuousOn x (Icc 0 T))
    (hN : ∀ t ∈ Icc 0 T, totalPop (x t) ≠ 0) :
    ContinuousOn (fun t ↦ adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t)) (Icc 0 T) := by
  have hN_cont : ContinuousOn (fun t ↦ totalPop (x t)) (Icc 0 T) :=
    continuous_totalPop.comp_continuousOn hx
  have hW_cont : ContinuousOn (fun t ↦ weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ (x t)) (Icc 0 T) :=
    (continuous_weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃).comp_continuousOn hx
  have hβ0_cont : ContinuousOn (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t)) (Icc 0 T) := by
    have hfn : (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t)) =
        fun t ↦ weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ (x t) / totalPop (x t) := by
      ext t; simp [infectionForce_apply, weightedInfectious_apply]
    rw [hfn]
    exact hW_cont.div hN_cont hN
  have hx0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) := (coordCLM 0).continuous.comp_continuousOn hx
  have h0 : ContinuousOn
      (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0 / totalPop (x t)) (Icc 0 T) :=
    hβ0_cont.sub ((hβ0_cont.mul hx0).div hN_cont hN)
  have h1 : ContinuousOn
      (fun t ↦ (β₁ * c₁ * x t 0 -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0) / totalPop (x t)) (Icc 0 T) :=
    (((continuousOn_const.mul hx0).sub (hβ0_cont.mul hx0)).div hN_cont hN)
  have h2 : ContinuousOn
      (fun t ↦ (β₂ * c₂ * x t 0 -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0) / totalPop (x t)) (Icc 0 T) :=
    (((continuousOn_const.mul hx0).sub (hβ0_cont.mul hx0)).div hN_cont hN)
  have h3 : ContinuousOn
      (fun t ↦ (β₃ * c₃ * x t 0 -
        infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0) / totalPop (x t)) (Icc 0 T) :=
    (((continuousOn_const.mul hx0).sub (hβ0_cont.mul hx0)).div hN_cont hN)
  exact continuous_hivState.comp_continuousOn (h0.prodMk (h1.prodMk (h2.prodMk h3)))

private lemma isCaratheodoryLipschitzOn_adjointVectorField
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx : ContinuousOn x (Icc 0 T))
    (hN : ∀ t ∈ Icc 0 T, totalPop (x t) ≠ 0)
    {u : ℝ → (Fin 3 → ℝ)} (hu : u ∈ admissibleControlSet T) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t lam ↦ adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x t) lam (u t))
      0 T (fun t ↦ ‖adjointLinearCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)‖) := by
  let L_smul : EuclideanSpace ℝ (Fin 4) →L[ℝ]
      (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))
      (coordCLM 0 - coordCLM 1)
  have hL0_cont : ContinuousOn
      (fun t ↦ (coordCLM 0 - coordCLM 1).smulRight
        (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t))) (Icc 0 T) :=
    L_smul.continuous.comp_continuousOn
      (continuousOn_adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ hx hN)
  have hL0_meas : AEStronglyMeasurable
      (fun t ↦ (coordCLM 0 - coordCLM 1).smulRight
        (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t)))
      (volume.restrict (Icc 0 T)) :=
    hL0_cont.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hL0_cont
  have hu_coord : ∀ k : Fin 3,
      AEStronglyMeasurable (fun t ↦ u t k) (volume.restrict (Icc 0 T)) := fun k ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).continuous
      ).comp_aestronglyMeasurable (mem_admissibleControlSet_iff.mp hu).1
  have hA_meas : AEStronglyMeasurable
      (fun t ↦ adjointLinearCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t))
      (volume.restrict (Icc 0 T)) := by
    refine (((((aestronglyMeasurable_const.sub (hu_coord 0)).smul hL0_meas).add
      ((hu_coord 1).smul aestronglyMeasurable_const)).add
      ((hu_coord 2).smul aestronglyMeasurable_const)).add aestronglyMeasurable_const)
  let L₁ := (coordCLM 1 - coordCLM 2).smulRight (hivState 0 θ 0 0)
  let L₂ := (coordCLM 2 - coordCLM 3).smulRight (hivState 0 0 π 0)
  let L_c := (coordCLM 0).smulRight (hivState μ 0 0 0) +
    (coordCLM 1).smulRight (hivState 0 (μ + δ) 0 0) +
    (coordCLM 2).smulRight (hivState 0 0 (δ + μ) 0) +
    (coordCLM 3).smulRight (hivState 0 (-δ) (-δ) (α + μ))
  have hA_norm_int : IntegrableOn
      (fun t ↦ ‖adjointLinearCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)‖) (Icc 0 T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top hA_meas.norm
      (max 0 C₀ + ‖L₁‖ + ‖L₂‖ + ‖L_c‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hu0 := (mem_admissibleControlSet_iff.mp hu).2 t ht 0
    have hu1 := (mem_admissibleControlSet_iff.mp hu).2 t ht 1
    have hu2 := (mem_admissibleControlSet_iff.mp hu).2 t ht 2
    have h1u0 : ‖1 - u t 0‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu0.1, hu0.2]
    have h1u1 : ‖u t 1‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu1.1, hu1.2]
    have h1u2 : ‖u t 2‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hu2.1, hu2.2]
    have hC₀_t : ‖(coordCLM 0 - coordCLM 1).smulRight
        (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t))‖ ≤ max 0 C₀ :=
      (hC₀ t ht).trans (le_max_right 0 C₀)
    have h1 : ‖adjointLinearCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)‖ ≤
        ‖(1 - u t 0) • (coordCLM 0 - coordCLM 1).smulRight
            (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t)) +
          u t 1 • L₁ + u t 2 • L₂‖ + ‖L_c‖ :=
      norm_add_le _ _
    have h2 : ‖(1 - u t 0) • (coordCLM 0 - coordCLM 1).smulRight
            (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t)) +
          u t 1 • L₁ + u t 2 • L₂‖ ≤
        ‖(1 - u t 0) • (coordCLM 0 - coordCLM 1).smulRight
            (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t)) +
          u t 1 • L₁‖ + ‖u t 2 • L₂‖ :=
      norm_add_le _ _
    have h3 : ‖(1 - u t 0) • (coordCLM 0 - coordCLM 1).smulRight
            (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t)) +
          u t 1 • L₁‖ ≤
        ‖(1 - u t 0) • (coordCLM 0 - coordCLM 1).smulRight
            (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t))‖ + ‖u t 1 • L₁‖ :=
      norm_add_le _ _
    have h4 : ‖(1 - u t 0) • (coordCLM 0 - coordCLM 1).smulRight
            (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t))‖ ≤ max 0 C₀ := by
      rw [norm_smul]
      calc ‖1 - u t 0‖ * ‖(coordCLM 0 - coordCLM 1).smulRight
              (adjointInfectionVec β₁ β₂ β₃ c₁ c₂ c₃ (x t))‖
        _ ≤ 1 * max 0 C₀ := mul_le_mul h1u0 hC₀_t (norm_nonneg _) zero_le_one
        _ = max 0 C₀ := one_mul _
    have h5 : ‖u t 1 • L₁‖ ≤ ‖L₁‖ := by
      rw [norm_smul]
      calc ‖u t 1‖ * ‖L₁‖ ≤ 1 * ‖L₁‖ :=
            mul_le_mul_of_nonneg_right h1u1 (norm_nonneg _)
        _ = ‖L₁‖ := one_mul _
    have h6 : ‖u t 2 • L₂‖ ≤ ‖L₂‖ := by
      rw [norm_smul]
      calc ‖u t 2‖ * ‖L₂‖ ≤ 1 * ‖L₂‖ :=
            mul_le_mul_of_nonneg_right h1u2 (norm_nonneg _)
        _ = ‖L₂‖ := one_mul _
    linarith
  have hg_int : IntegrableOn (fun _ : ℝ ↦ hivState 0 (-a) 0 0) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hlin := ODE.isCaratheodoryLipschitzOn_linear hT hA_meas hA_norm_int hg_int
  have hfn : (fun t lam ↦ adjointLinearCLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t) lam +
        hivState 0 (-a) 0 0) =
      (fun t lam ↦ adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x t) lam (u t)) := by
    ext t lam i
    rw [adjointVectorField_eq_linear_add_const]
  rwa [hfn] at hlin

/-- **Existence and uniqueness of the adjoint co-state trajectory** solving the backward linear
Carathéodory ODE system (5.01) subject to the terminal transversality condition (5.02)
$\lambda(T) = 0$ (`Corr_paper_ODE.tex:835-860`). -/
theorem existsUnique_adjoint_solution
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx : ContinuousOn x (Icc 0 T))
    (hN : ∀ t ∈ Icc 0 T, totalPop (x t) ≠ 0)
    {u : ℝ → (Fin 3 → ℝ)} (hu : u ∈ admissibleControlSet T) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval lam 0 T ∧
      lam T = 0 ∧
      (∀ t ∈ Icc 0 T,
        lam t = -∫ s in t..T,
          adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x s) (lam s) (u s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt lam
          (adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x t) (lam t) (u t)) t) ∧
      ∀ q : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          q t = -∫ s in t..T,
            adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x s) (q s) (u s)) →
        EqOn q lam (Icc 0 T) := by
  have hf := isCaratheodoryLipschitzOn_adjointVectorField
    β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a hT hx hN hu
  refine ⟨hf.backwardSol 0, hf.absolutelyContinuousOnInterval_backwardSol 0,
    hf.backwardSol_terminal 0, fun t ht ↦ ?_, hf.ae_hasDerivAt_backwardSol 0,
    fun q hq hq_sol ↦ hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hq fun t ht ↦ ?_⟩
  · simpa only [zero_sub] using hf.backwardSol_eq_sub_intervalIntegral 0 t ht
  · simpa only [zero_sub] using hq_sol t ht

private lemma controlHamiltonian_eq_separableQuadObjective
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ x lam u =
      Dynamics.separableQuadObjective
        ![b₁, b₂, b₃]
        ![(β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) * x 0 / totalPop x *
            (lam 1 - lam 0),
          θ * x 1 * (lam 1 - lam 2),
          π * x 2 * (lam 2 - lam 3)]
        (a * x 1 +
          lam 0 * (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0 - μ * x 0) +
          lam 1 * (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0 - (μ + δ) * x 1) +
          lam 2 * (-(δ + μ) * x 2) +
          lam 3 * (δ * x 1 + δ * x 2 - (α + μ) * x 3))
        u := by
  rw [controlHamiltonian_eq, Dynamics.separableQuadObjective_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    infectionForce_apply, div_eq_mul_inv]
  ring

private lemma separableQuadMinimizer_eq_optimalControlCharacterization
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 4)) :
    Dynamics.separableQuadMinimizer (l := fun _ : Fin 3 ↦ (0 : ℝ))
        (u := fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
        ![b₁, b₂, b₃]
        ![(β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) * x 0 / totalPop x *
            (lam 1 - lam 0),
          θ * x 1 * (lam 1 - lam 2),
          π * x 2 * (lam 2 - lam 3)] =
      optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ x lam := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Dynamics.separableQuadMinimizer_apply,
      Dynamics.quadControlMinimizer_apply, Set.coe_projIcc, Matrix.cons_val_zero,
      optimalControlCharacterization_apply_zero]
    congr 2
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Dynamics.separableQuadMinimizer_apply,
      Dynamics.quadControlMinimizer_apply, Set.coe_projIcc, Matrix.cons_val_one,
      Matrix.cons_val_zero, optimalControlCharacterization_apply_one]
  · simp only [Fin.reduceFinMk, Fin.isValue, Dynamics.separableQuadMinimizer_apply,
      Dynamics.quadControlMinimizer_apply, Set.coe_projIcc, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, optimalControlCharacterization_apply_two]

/-- **Pontryagin box-projected optimality characterization (Theorem 6, equations (5.1)–(5.3))**
(`Corr_paper_ODE.tex:861-873`). For $b_1, b_2, b_3 > 0$, a control vector
$u^* \in [0, 1]^3$ minimizes the Pontryagin Hamiltonian $u \mapsto H(x, \lambda, u)$ over
`controlValueBox` if and only if $u^*$ is given by the projected formulas (5.1)–(5.3). -/
theorem optimal_control_characterization_iff
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ) {b₁ b₂ b₃ : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (x lam : EuclideanSpace ℝ (Fin 4))
    {u_star : Fin 3 → ℝ} (hu_star : u_star ∈ controlValueBox) :
    IsMinOn (fun u ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ x lam u)
        controlValueBox u_star ↔
      u_star = optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ x lam := by
  have hbox : controlValueBox = {w : Fin 3 → ℝ | ∀ i : Fin 3, w i ∈ Icc (0 : ℝ) 1} := by
    ext w; exact mem_controlValueBox_iff
  have hB : ∀ i : Fin 3, 0 < (![b₁, b₂, b₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> assumption
  have hfn : (fun u ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ x lam u) =
      Dynamics.separableQuadObjective ![b₁, b₂, b₃]
        ![(β₁ * c₁ * x 1 + β₂ * c₂ * x 2 + β₃ * c₃ * x 3) * x 0 / totalPop x *
            (lam 1 - lam 0),
          θ * x 1 * (lam 1 - lam 2),
          π * x 2 * (lam 2 - lam 3)]
        (a * x 1 +
          lam 0 * (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0 - μ * x 0) +
          lam 1 * (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 x * x 0 - (μ + δ) * x 1) +
          lam 2 * (-(δ + μ) * x 2) +
          lam 3 * (δ * x 1 + δ * x 2 - (α + μ) * x 3)) :=
    funext (controlHamiltonian_eq_separableQuadObjective
      Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ x lam)
  rw [hfn, hbox, ← separableQuadMinimizer_eq_optimalControlCharacterization]
  exact Dynamics.isMinOn_separableQuadObjective_iff (fun _ ↦ zero_le_one) hB _
    (hbox ▸ hu_star)

/-- **Theorem 6 (Pontryagin Adjoint System, Transversality, and Optimality Characterization)**
(`Corr_paper_ODE.tex:832-874`). For any state trajectory $x^*$ continuous on $[0, T]$ with
$N(x^*(t)) \ne 0$ and any admissible control $u^* \in U$, there exists a unique adjoint co-state
trajectory $\lambda = (\lambda_S, \lambda_{I_1}, \lambda_{I_2}, \lambda_A)$ on $[0, T]$ satisfying
the adjoint differential equations (5.01) $d\lambda / dt = -\nabla_x H(x^*(t), \lambda(t), u^*(t))$
almost everywhere with terminal transversality condition (5.02) $\lambda(T) = 0$, and at every
$t \in [0, T]$ the control $u^*(t)$ minimizes the Hamiltonian $u \mapsto H(x^*(t), \lambda(t), u)$
over $[0, 1]^3$ if and only if $u^*(t)$ satisfies the explicit projected characterization
(5.1)–(5.3). -/
theorem optimal_control_pontryagin_system
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ) {b₁ b₂ b₃ T : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hT : 0 ≤ T)
    {x_star : ℝ → EuclideanSpace ℝ (Fin 4)} (hx_star : ContinuousOn x_star (Icc 0 T))
    (hN : ∀ t ∈ Icc 0 T, totalPop (x_star t) ≠ 0)
    {u_star : ℝ → (Fin 3 → ℝ)} (hu_star : u_star ∈ admissibleControlSet T) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval lam 0 T ∧
      lam T = 0 ∧
      (∀ t ∈ Icc 0 T,
        lam t = -∫ s in t..T,
          adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star s) (lam s) (u_star s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt lam
          (adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star t) (lam t) (u_star t)) t) ∧
      (∀ t ∈ Icc 0 T,
        HasGradientAt
          (fun y ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
            y (lam t) (u_star t))
          (-adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star t) (lam t) (u_star t))
          (x_star t)) ∧
      (∀ t ∈ Icc 0 T,
        IsMinOn
          (fun u ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
            (x_star t) (lam t) u)
          controlValueBox (u_star t) ↔
        u_star t =
          optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ (x_star t) (lam t)) := by
  obtain ⟨lam, hAC, hT_zero, hint, hderiv, _⟩ :=
    existsUnique_adjoint_solution β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a hT hx_star hN hu_star
  refine ⟨lam, hAC, hT_zero, hint, hderiv, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact hasGradientAt_controlHamiltonian_state_eq_neg_adjointVectorField
      Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ (hN t ht) (lam t) (u_star t)
  · exact optimal_control_characterization_iff
      Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a hb₁ hb₂ hb₃ (x_star t) (lam t)
      (mem_controlValueBox_iff.mpr ((mem_admissibleControlSet_iff.mp hu_star).2 t ht))

end Papers.arxiv_2304_08251
