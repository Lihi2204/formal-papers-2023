module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Christian Moya, Wing Tat
   Leung, Guang Lin, Hayden Schaeffer, "Bayesian deep operator learning for homogenized to
   fine-scale maps for multiscale PDE", arXiv:2308.14188 (v1), https://arxiv.org/abs/2308.14188.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.OperatorApproximation.BranchTrunk
public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import PaperLib.Analysis.Approximation.OperatorApproximation.Witnesses

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Deep Operator Networks: Stacked Architecture, Universal Approximation, and Sharpness

Formalizes the mathematical content of Section 3 ("A Brief Review of Deep Operator Networks",
lines 190–206 of `main.tex` and Figure 1 in `deepo.tex`) of Zecheng Zhang, Christian Moya,
Wing Tat Leung, Guang Lin, and Hayden Schaeffer, *Bayesian deep operator learning for homogenized
to fine-scale maps for multiscale PDE*, `arXiv:2308.14188v1`, under standard Lean axioms.

## Main declarations

* Sensor discretization (`Papers.arxiv_2308_14188`):
  `sensorDiscretize`, `sensorDiscretize_def`, `sensorDiscretize_ofLp`, `sensorDiscretizeLinearMap`,
  `sensorDiscretize_eq_iff`, `continuous_sensorDiscretize_continuousMap`,
  `exists_continuousMap_sensorDiscretize_ne_of_ne`.
* Stacked and unstacked Deep Operator Network architectures (`Papers.arxiv_2308_14188`):
  `StackedDeepONet`, `StackedDeepONet.branchVec`, `StackedDeepONet.evalSensors`,
  `StackedDeepONet.evalOp`, `StackedDeepONet.toContinuousMap`,
  `StackedDeepONet.continuous_toContinuousMap_operator`, `UnstackedDeepONet`,
  `stackedBranchEquiv`, `StackedDeepONet.equivUnstacked`, `exists_pos_stackedDeepONet_approx`.
* Two-layer Chen–Chen parameterized DON realization (`Papers.arxiv_2308_14188`):
  `chenChenDONRealize`, `StackedDeepONet.ofChenChenParams`,
  `StackedDeepONet.evalOp_ofChenChenParams_eq`,
  `StackedDeepONet.continuous_branchSubnets_ofChenChenParams`,
  `StackedDeepONet.continuous_trunkNet_ofChenChenParams`.
* Sharpness counterexamples on infinite-dimensional Banach spaces (`Papers.arxiv_2308_14188`):
  `unitCube`, `erratum2_polynomial_activation_counterexample`,
  `erratum2_polynomial_activation_counterexample_oneDim`,
  `erratum2_constant_activation_counterexample`, `erratum2_empty_sensor_domain_obstruction`.
* Sharp repaired DON universal approximation theorems and neural activations
  (`Papers.arxiv_2308_14188`):
  `don_universal_approx`, `don_universal_approx_continuous_norm`,
  `don_universal_approx_allow_empty`, `don_universal_approx_oneDim`, `logisticSigmoid`,
  `contDiff_logisticSigmoid`, `isTauberWiener_logisticSigmoid`, `don_universal_approx_tanh`,
  `don_universal_approx_relu`, `don_universal_approx_exp`, `don_universal_approx_logisticSigmoid`,
  `don_volterra_banach_witness`.

## Source correspondence

* `main.tex` Section 3 (`sec:DON-review`), lines 191–195: two-layer parameterized operator
  approximation formula (`chenChenDONRealize`, `StackedDeepONet.ofChenChenParams`,
  `StackedDeepONet.evalOp_ofChenChenParams_eq`) and universal approximation theorems
  (`don_universal_approx`, `don_universal_approx_continuous_norm`, `don_universal_approx_oneDim`,
  `don_universal_approx_tanh`, `don_universal_approx_relu`, `don_universal_approx_exp`,
  `don_universal_approx_logisticSigmoid`, `don_volterra_banach_witness`).
* `main.tex` Section 3, lines 197–204 and `deepo.tex` lines 1–56 (Figure 1, `deepo_structure`):
  sensor vector $u = [u(y_1), \dots, u(y_N)]^\intercal$ (`sensorDiscretize`), stacked collection
  of $K$ branch sub-networks outputting $(b_1, \dots, b_K)^\top$ (`StackedDeepONet`,
  `StackedDeepONet.branchVec`), trunk network mapping $x \in \mathbb{R}^d$ to
  $(t_1, \dots, t_K)^\top$, Euclidean inner product $\bigotimes$ in $\mathbb{R}^K$
  (`StackedDeepONet.evalSensors`, `StackedDeepONet.evalOp`), and equivalence with unstacked vector
  branch networks (`UnstackedDeepONet`, `StackedDeepONet.equivUnstacked`).
* `main.tex` Section 3, lines 205–206: mesh-free prediction at arbitrary target locations
  $x \in \mathbb{R}^d$ (`StackedDeepONet.continuous_evalOp_query`,
  `StackedDeepONet.evalOp_restrict_eq`, `StackedDeepONet.toContinuousMap`).

## Formalization Notes

In `arXiv:2308.14188v1` Section 3 (`main.tex` lines 191–195):
1. Line 191 writes $K_2 \subset \mathbb{R}$ while line 192 selects $\omega_k \in \mathbb{R}^d$ and
   line 193 evaluates $\omega_k \cdot x + \zeta_k$ for $x \in K_2$ (matching `deepo.tex` line 37,
   $x \in \mathbb{R}^d$). Both the $d$-dimensional formulation $K_2 \subseteq \mathbb{R}^d$
   (`don_universal_approx`) and the scalar $d = 1$ specialization $K_2 \subseteq \mathbb{R}$
   (`don_universal_approx_oneDim`) are formalized here.
2. Lines 191–195 omit the Tauber–Wiener (non-polynomial) hypothesis on the activation function $g$
   required in Chen & Chen (1995, Theorem 5) and Lu et al. (2021, Theorem 2), and state positive
   sensor count $N \ge 1$ with $y_j \in K_1$ without excluding $K_1 = \emptyset$. On the
   infinite-dimensional Banach space $X = C([0, 1], \mathbb{R})$ with nonempty compact $K_1$,
   nonempty compact $K_2 = [0, 1]^d$ (as well as scalar $K_2 = [0, 1] \subseteq \mathbb{R}$), and
   nonempty compact $V \subseteq C(K_1, \mathbb{R})$, every polynomial activation $g(t) = P(t)$
   fails universal approximation uniformly (`erratum2_polynomial_activation_counterexample`,
   `erratum2_polynomial_activation_counterexample_oneDim`), and $K_1 = \emptyset$ admits no
   $N > 0$ with $y_j \in K_1$ (`erratum2_empty_sensor_domain_obstruction`). Adding
   `Real.IsTauberWiener g` and `K₁.Nonempty` (or allowing `N = 0` when `K₁ = ∅` via
   `don_universal_approx_allow_empty`) restores the full theorem.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Polynomial

namespace Papers.arxiv_2308_14188

open PaperLib

/-! ### 1. Sensor Discretization -/

/-- Sensor discretization map evaluating an input function `u : X → ℝ` at `N` sensor locations
`y : Fin N → X` to form the Euclidean feature vector
`[u (y 0), …, u (y (N - 1))]ᵀ : EuclideanSpace ℝ (Fin N)`. -/
def sensorDiscretize {X : Type*} {N : ℕ} (y : Fin N → X) (u : X → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ u (y j)

/-- Definitional unfolding of `sensorDiscretize`. -/
theorem sensorDiscretize_def {X : Type*} {N : ℕ} (y : Fin N → X) (u : X → ℝ) :
    sensorDiscretize y u = WithLp.toLp 2 fun j ↦ u (y j) := rfl

@[simp, grind =]
theorem sensorDiscretize_ofLp {X : Type*} {N : ℕ} (y : Fin N → X) (u : X → ℝ) (j : Fin N) :
    (sensorDiscretize y u).ofLp j = u (y j) := rfl

@[simp]
theorem sensorDiscretize_zero {X : Type*} {N : ℕ} (y : Fin N → X) :
    sensorDiscretize y (0 : X → ℝ) = 0 := by
  ext j; simp

@[simp]
theorem sensorDiscretize_add {X : Type*} {N : ℕ} (y : Fin N → X) (u v : X → ℝ) :
    sensorDiscretize y (u + v) = sensorDiscretize y u + sensorDiscretize y v := by
  ext j; simp

@[simp]
theorem sensorDiscretize_sub {X : Type*} {N : ℕ} (y : Fin N → X) (u v : X → ℝ) :
    sensorDiscretize y (u - v) = sensorDiscretize y u - sensorDiscretize y v := by
  ext j; simp

@[simp]
theorem sensorDiscretize_smul {X : Type*} {N : ℕ} (y : Fin N → X) (c : ℝ) (u : X → ℝ) :
    sensorDiscretize y (c • u) = c • sensorDiscretize y u := by
  ext j; simp

/-- `sensorDiscretize y` bundled as an `ℝ`-linear map `(X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)`. -/
def sensorDiscretizeLinearMap {X : Type*} {N : ℕ} (y : Fin N → X) :
    (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun := sensorDiscretize y
  map_add' := sensorDiscretize_add y
  map_smul' := sensorDiscretize_smul y

/-- Definitional unfolding of `sensorDiscretizeLinearMap`. -/
theorem sensorDiscretizeLinearMap_def {X : Type*} {N : ℕ} (y : Fin N → X) :
    (sensorDiscretizeLinearMap y : (X → ℝ) → EuclideanSpace ℝ (Fin N)) =
      sensorDiscretize y := rfl

@[simp, grind =]
theorem sensorDiscretizeLinearMap_apply {X : Type*} {N : ℕ} (y : Fin N → X) (u : X → ℝ) :
    sensorDiscretizeLinearMap y u = sensorDiscretize y u := rfl

/-- Two input functions have identical sensor discretizations under `y` if and only if they take
identical values at every sensor location `y j`. -/
theorem sensorDiscretize_eq_iff {X : Type*} {N : ℕ} {y : Fin N → X} {u v : X → ℝ} :
    sensorDiscretize y u = sensorDiscretize y v ↔ ∀ j : Fin N, u (y j) = v (y j) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ by ext j; exact h j⟩
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp j) h

/-- Continuity of sensor discretization on `C(α, ℝ)` with respect to the compact-open topology. -/
@[fun_prop]
theorem continuous_sensorDiscretize_continuousMap {α : Type*} [TopologicalSpace α] {N : ℕ}
    (y : Fin N → α) :
    Continuous (fun u : C(α, ℝ) ↦ sensorDiscretize y u) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_eval_const (y j))

/-- Sensor discretization is not invariant to changing sensor locations: whenever two sensor tuples
`y₁, y₂ : Fin N → X` in a metric space disagree at some index `j₀`, there exists a continuous
input function `u : C(X, ℝ)` whose discretized vectors under `y₁` and `y₂` differ. -/
theorem exists_continuousMap_sensorDiscretize_ne_of_ne {X : Type*} [MetricSpace X] {N : ℕ}
    {y₁ y₂ : Fin N → X} (j₀ : Fin N) (hne : y₁ j₀ ≠ y₂ j₀) :
    ∃ u : C(X, ℝ), sensorDiscretize y₁ u ≠ sensorDiscretize y₂ u := by
  let u : C(X, ℝ) := ⟨fun z ↦ dist z (y₁ j₀), continuous_id.dist continuous_const⟩
  refine ⟨u, fun heq ↦ ?_⟩
  have hj := (congrArg (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp j₀) heq).symm
  change dist (y₂ j₀) (y₁ j₀) = dist (y₁ j₀) (y₁ j₀) at hj
  rw [dist_self] at hj
  exact hne (dist_eq_zero.mp hj).symm

/-! ### 2. Stacked and Unstacked Deep Operator Network Architectures -/

/-- **Stacked Deep Operator Network (DON)** with `N` input sensors, target spatial dimension `d`,
and latent inner-product dimension `K`.

Comprises `K` scalar-output branch sub-networks `branchSubnets : Fin K → (EuclideanSpace ℝ (Fin N)
→ ℝ)` producing `(b_1, …, b_K)ᵀ` from the discretized input vector and a trunk network
`trunkNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)` producing `(t_1, …, t_K)ᵀ` from
the target location `x ∈ ℝ^d`. -/
@[ext]
structure StackedDeepONet (N d K : ℕ) where
  /-- Stacked collection of `K` scalar-output branch sub-networks. -/
  branchSubnets : Fin K → (EuclideanSpace ℝ (Fin N) → ℝ)
  /-- Trunk network mapping spatial query points in `ℝ^d` to `ℝ^K`. -/
  trunkNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)

/-- Stacked branch output vector `(b_1, …, b_K)ᵀ : EuclideanSpace ℝ (Fin K)` assembled from the
`K` branch sub-networks of `D`. -/
def StackedDeepONet.branchVec {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ D.branchSubnets k uVec

/-- Definitional unfolding of `StackedDeepONet.branchVec`. -/
theorem StackedDeepONet.branchVec_def {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) :
    D.branchVec uVec = WithLp.toLp 2 fun k ↦ D.branchSubnets k uVec := rfl

@[simp, grind =]
theorem StackedDeepONet.branchVec_ofLp {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (k : Fin K) :
    (D.branchVec uVec).ofLp k = D.branchSubnets k uVec := rfl

/-- The stacked branch vector `D.branchVec` is continuous if and only if each individual branch
sub-network `D.branchSubnets k` is continuous. -/
theorem StackedDeepONet.continuous_branchVec_iff {N d K : ℕ} (D : StackedDeepONet N d K) :
    Continuous D.branchVec ↔ ∀ k : Fin K, Continuous (D.branchSubnets k) := by
  refine ⟨fun hc k ↦ ?_, fun hc ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi hc)⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hc

/-- Sensor-level output of a stacked DeepONet at discretized sensor vector `uVec ∈ ℝ^N` and target
location `x ∈ ℝ^d`, defined via the Euclidean inner product `⟪D.branchVec uVec, D.trunkNet x⟫_ℝ`
in `ℝ^K`. -/
def StackedDeepONet.evalSensors {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪D.branchVec uVec, D.trunkNet x⟫_ℝ

/-- Definitional unfolding of `StackedDeepONet.evalSensors`. -/
theorem StackedDeepONet.evalSensors_def {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    D.evalSensors uVec x = ⟪D.branchVec uVec, D.trunkNet x⟫_ℝ := rfl

/-- Coordinate expansion of the `ℝ^K` inner product in `StackedDeepONet.evalSensors` as
`∑ k : Fin K, b_k * t_k`. -/
theorem StackedDeepONet.evalSensors_eq_sum {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    D.evalSensors uVec x = ∑ k : Fin K, D.branchSubnets k uVec * (D.trunkNet x).ofLp k := by
  rw [evalSensors_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Joint continuity of `StackedDeepONet.evalSensors` when all branch sub-networks and the trunk
network are continuous. -/
theorem StackedDeepONet.continuous_evalSensors {N d K : ℕ} {D : StackedDeepONet N d K}
    (hBr : ∀ k : Fin K, Continuous (D.branchSubnets k)) (hTr : Continuous D.trunkNet) :
    Continuous (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin d) ↦
      D.evalSensors p.1 p.2) :=
  (((D.continuous_branchVec_iff.mpr hBr).comp continuous_fst).inner (hTr.comp continuous_snd))

/-- Continuity of `x ↦ D.evalSensors uVec x` in the spatial query point `x ∈ ℝ^d` for any fixed
discretized sensor vector `uVec`, requiring only continuity of `D.trunkNet`. -/
theorem StackedDeepONet.continuous_evalSensors_right {N d K : ℕ} {D : StackedDeepONet N d K}
    (hTr : Continuous D.trunkNet) (uVec : EuclideanSpace ℝ (Fin N)) :
    Continuous (D.evalSensors uVec) :=
  continuous_const.inner hTr

/-- Operator-level evaluation of a stacked DeepONet `D` on an input function `u : X → ℝ` sampled at
sensors `y : Fin N → X` and evaluated at an arbitrary mesh-free target point `x ∈ ℝ^d`. -/
def StackedDeepONet.evalOp {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  D.evalSensors (sensorDiscretize y u) x

/-- Definitional unfolding of `StackedDeepONet.evalOp`. -/
theorem StackedDeepONet.evalOp_def {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    D.evalOp y u x = D.evalSensors (sensorDiscretize y u) x := rfl

@[simp, grind =]
theorem StackedDeepONet.evalOp_apply {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    D.evalOp y u x = ⟪D.branchVec (sensorDiscretize y u), D.trunkNet x⟫_ℝ := rfl

/-- Coordinate sum expansion of `StackedDeepONet.evalOp`. -/
theorem StackedDeepONet.evalOp_eq_sum {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    D.evalOp y u x =
      ∑ k : Fin K, D.branchSubnets k (sensorDiscretize y u) * (D.trunkNet x).ofLp k :=
  D.evalSensors_eq_sum (sensorDiscretize y u) x

/-- `StackedDeepONet.evalOp` depends on the input function `u` solely through its sensor values
`u (y j)`. -/
theorem StackedDeepONet.evalOp_congr_sensors {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    {y : Fin N → X} {u₁ u₂ : X → ℝ} (h : ∀ j : Fin N, u₁ (y j) = u₂ (y j)) :
    D.evalOp y u₁ = D.evalOp y u₂ := by
  ext x
  rw [evalOp_def, evalOp_def, sensorDiscretize_eq_iff.mpr h]

/-- **Mesh-free spatial continuity**: when `D.trunkNet` is continuous, `D.evalOp y u` defines a
globally continuous function of the target location `x : EuclideanSpace ℝ (Fin d)` for every input
function `u : X → ℝ`. -/
theorem StackedDeepONet.continuous_evalOp_query {N d K : ℕ} {D : StackedDeepONet N d K}
    (hTr : Continuous D.trunkNet) {X : Type*} (y : Fin N → X) (u : X → ℝ) :
    Continuous (D.evalOp y u) :=
  D.continuous_evalSensors_right hTr (sensorDiscretize y u)

/-- **Mesh-free evaluation consistency**: restricting `D.evalOp y u` to any test set or mesh
`X_test : Set (EuclideanSpace ℝ (Fin d))` agrees at every query point `x : X_test` with direct
evaluation of `D` at `(x : EuclideanSpace ℝ (Fin d))`, without retraining or re-discretizing the
output domain. -/
theorem StackedDeepONet.evalOp_restrict_eq {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (X_test : Set (EuclideanSpace ℝ (Fin d))) (x : X_test) :
    X_test.domRestrict (D.evalOp y u) x = D.evalOp y u (x : EuclideanSpace ℝ (Fin d)) := rfl

/-- Continuous-map lift of `StackedDeepONet.evalOp` onto any output domain
`K₂ : Set (EuclideanSpace ℝ (Fin d))` when the trunk network is continuous. -/
def StackedDeepONet.toContinuousMap {N d K : ℕ} (D : StackedDeepONet N d K)
    (hTr : Continuous D.trunkNet) {X : Type*} (y : Fin N → X)
    (K₂ : Set (EuclideanSpace ℝ (Fin d))) (u : X → ℝ) : C(K₂, ℝ) where
  toFun x := D.evalOp y u (x : EuclideanSpace ℝ (Fin d))
  continuous_toFun := (D.continuous_evalOp_query hTr y u).comp continuous_subtype_val

/-- Definitional unfolding of `StackedDeepONet.toContinuousMap`. -/
theorem StackedDeepONet.toContinuousMap_def {N d K : ℕ} (D : StackedDeepONet N d K)
    (hTr : Continuous D.trunkNet) {X : Type*} (y : Fin N → X)
    (K₂ : Set (EuclideanSpace ℝ (Fin d))) (u : X → ℝ) :
    (D.toContinuousMap hTr y K₂ u : K₂ → ℝ) =
      fun x : K₂ ↦ D.evalOp y u (x : EuclideanSpace ℝ (Fin d)) := rfl

@[simp, grind =]
theorem StackedDeepONet.toContinuousMap_apply {N d K : ℕ} (D : StackedDeepONet N d K)
    (hTr : Continuous D.trunkNet) {X : Type*} (y : Fin N → X)
    (K₂ : Set (EuclideanSpace ℝ (Fin d))) (u : X → ℝ) (x : K₂) :
    D.toContinuousMap hTr y K₂ u x = D.evalOp y u (x : EuclideanSpace ℝ (Fin d)) := rfl

/-- When `K₂` is compact and all branch sub-networks and the trunk network of `D` are continuous,
`D.toContinuousMap` induces a continuous operator `V → C(K₂, ℝ)` on any subset
`V ⊆ C(K₁, ℝ)`. -/
theorem StackedDeepONet.continuous_toContinuousMap_operator {N d K : ℕ}
    {D : StackedDeepONet N d K} (hBr : ∀ k : Fin K, Continuous (D.branchSubnets k))
    (hTr : Continuous D.trunkNet) {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (y : Fin N → K₁) {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    (V : Set C(K₁, ℝ)) :
    Continuous (fun u : V ↦ D.toContinuousMap hTr y K₂ (u : C(K₁, ℝ))) := by
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  let φ : C(V × K₂, ℝ) :=
    { toFun := fun ux ↦ D.evalOp y (ux.1 : C(K₁, ℝ)) (ux.2 : EuclideanSpace ℝ (Fin d))
      continuous_toFun := by
        have h1 : Continuous (fun ux : V × K₂ ↦ sensorDiscretize y (ux.1 : C(K₁, ℝ))) :=
          (continuous_sensorDiscretize_continuousMap y).comp
            (continuous_subtype_val.comp continuous_fst)
        have h2 : Continuous (fun ux : V × K₂ ↦ (ux.2 : EuclideanSpace ℝ (Fin d))) :=
          continuous_subtype_val.comp continuous_snd
        exact (D.continuous_evalSensors hBr hTr).comp (h1.prodMk h2) }
  have heq : (fun u : V ↦ D.toContinuousMap hTr y K₂ (u : C(K₁, ℝ))) =
      ⇑(ContinuousMap.curry φ) := by
    ext u x; rfl
  rw [heq]
  exact (ContinuousMap.curry φ).continuous

/-- **Unstacked Deep Operator Network** parameterized by a single vector-valued branch network
`branchNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)` and trunk network
`trunkNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)`. -/
@[ext]
structure UnstackedDeepONet (N d K : ℕ) where
  /-- Vector-valued branch network mapping sensor vectors in `ℝ^N` to `ℝ^K`. -/
  branchNet : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)
  /-- Trunk network mapping spatial query points in `ℝ^d` to `ℝ^K`. -/
  trunkNet : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)

/-- Sensor-level evaluation of an `UnstackedDeepONet` via the Euclidean inner product in `ℝ^K`. -/
def UnstackedDeepONet.evalSensors {N d K : ℕ} (U : UnstackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪U.branchNet uVec, U.trunkNet x⟫_ℝ

/-- Operator-level evaluation of an `UnstackedDeepONet` on `u : X → ℝ` via `sensorDiscretize y`. -/
def UnstackedDeepONet.evalOp {N d K : ℕ} (U : UnstackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  U.evalSensors (sensorDiscretize y u) x

@[simp, grind =]
theorem UnstackedDeepONet.evalOp_apply {N d K : ℕ} (U : UnstackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    U.evalOp y u x = ⟪U.branchNet (sensorDiscretize y u), U.trunkNet x⟫_ℝ := rfl

/-- Canonical equivalence between a `K`-tuple of scalar branch sub-networks
`Fin K → (EuclideanSpace ℝ (Fin N) → ℝ)` and a single vector-valued branch network
`EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)`. -/
def stackedBranchEquiv (N K : ℕ) :
    (Fin K → (EuclideanSpace ℝ (Fin N) → ℝ)) ≃
      (EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) where
  toFun b uVec := WithLp.toLp 2 fun k ↦ b k uVec
  invFun B k uVec := (B uVec).ofLp k
  left_inv b := by ext k uVec; rfl
  right_inv B := by ext uVec k; rfl

@[simp, grind =]
theorem stackedBranchEquiv_apply_ofLp {N K : ℕ}
    (b : Fin K → (EuclideanSpace ℝ (Fin N) → ℝ)) (uVec : EuclideanSpace ℝ (Fin N)) (k : Fin K) :
    (stackedBranchEquiv N K b uVec).ofLp k = b k uVec := rfl

@[simp, grind =]
theorem stackedBranchEquiv_symm_apply {N K : ℕ}
    (B : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) (k : Fin K)
    (uVec : EuclideanSpace ℝ (Fin N)) :
    (stackedBranchEquiv N K).symm B k uVec = (B uVec).ofLp k := rfl

/-- Converts a `StackedDeepONet` into the corresponding `UnstackedDeepONet`. -/
def StackedDeepONet.toUnstacked {N d K : ℕ} (D : StackedDeepONet N d K) :
    UnstackedDeepONet N d K where
  branchNet := D.branchVec
  trunkNet := D.trunkNet

/-- Splits an `UnstackedDeepONet` into its coordinate `StackedDeepONet`. -/
def StackedDeepONet.ofUnstacked {N d K : ℕ} (U : UnstackedDeepONet N d K) :
    StackedDeepONet N d K where
  branchSubnets := (stackedBranchEquiv N K).symm U.branchNet
  trunkNet := U.trunkNet

/-- Exact structural equivalence between stacked and unstacked Deep Operator Networks. -/
def StackedDeepONet.equivUnstacked (N d K : ℕ) :
    StackedDeepONet N d K ≃ UnstackedDeepONet N d K where
  toFun := StackedDeepONet.toUnstacked
  invFun := StackedDeepONet.ofUnstacked
  left_inv D := by ext k uVec <;> rfl
  right_inv U := by ext uVec k <;> rfl

@[simp, grind =]
theorem StackedDeepONet.branchVec_ofUnstacked {N d K : ℕ} (U : UnstackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) :
    (StackedDeepONet.ofUnstacked U).branchVec uVec = U.branchNet uVec := by
  ext k; rfl

@[simp, grind =]
theorem StackedDeepONet.trunkNet_ofUnstacked {N d K : ℕ} (U : UnstackedDeepONet N d K) :
    (StackedDeepONet.ofUnstacked U).trunkNet = U.trunkNet := rfl

/-- Converting a `StackedDeepONet` to `UnstackedDeepONet` preserves `evalSensors` identically. -/
theorem StackedDeepONet.evalSensors_toUnstacked {N d K : ℕ} (D : StackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    D.toUnstacked.evalSensors uVec x = D.evalSensors uVec x := rfl

/-- Converting a `StackedDeepONet` to `UnstackedDeepONet` preserves `evalOp` identically. -/
theorem StackedDeepONet.evalOp_toUnstacked {N d K : ℕ} (D : StackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    D.toUnstacked.evalOp y u x = D.evalOp y u x := rfl

/-- Converting an `UnstackedDeepONet` to `StackedDeepONet` preserves `evalSensors` identically. -/
theorem StackedDeepONet.evalSensors_ofUnstacked {N d K : ℕ} (U : UnstackedDeepONet N d K)
    (uVec : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin d)) :
    (StackedDeepONet.ofUnstacked U).evalSensors uVec x = U.evalSensors uVec x := by
  rw [StackedDeepONet.evalSensors_def, branchVec_ofUnstacked, trunkNet_ofUnstacked]
  rfl

/-- Converting an `UnstackedDeepONet` to `StackedDeepONet` preserves `evalOp` identically. -/
theorem StackedDeepONet.evalOp_ofUnstacked {N d K : ℕ} (U : UnstackedDeepONet N d K) {X : Type*}
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (StackedDeepONet.ofUnstacked U).evalOp y u x = U.evalOp y u x :=
  evalSensors_ofUnstacked U (sensorDiscretize y u) x

/-- **Stacked DeepONet Branch–Trunk Universal Approximation Theorem**: for any topological space
`X`, nonempty `K₁ ⊆ X`, compact `K₂ ⊆ EuclideanSpace ℝ (Fin d)`, compact `V ⊆ C(K₁, ℝ)`,
continuous operator `G : V → C(K₂, ℝ)`, and `ε > 0`, there exist `N > 0`, `K > 0`, sensors
`y : Fin N → K₁`, and a `StackedDeepONet N d K` with continuous branch sub-networks and continuous
trunk network uniformly approximating `G` within `ε` on `V × K₂`. -/
theorem exists_pos_stackedDeepONet_approx {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N K : ℕ) (_ : 0 < N) (_ : 0 < K) (y : Fin N → K₁) (D : StackedDeepONet N d K)
      (hTr : Continuous D.trunkNet),
      (∀ k : Fin K, Continuous (D.branchSubnets k)) ∧
        Continuous (fun u : V ↦ D.toContinuousMap hTr y K₂ (u : C(K₁, ℝ))) ∧
        ∀ (u : V) (x : K₂),
          |G u x - D.evalOp y (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε := by
  obtain ⟨N, K, hN, hK, y, gBr, fTr, hgBr, hfTr, hbt⟩ :=
    ContinuousMap.exists_pos_branch_trunk_approx hK₁ hK₂ hV hG hε
  let D : StackedDeepONet N d K := StackedDeepONet.ofUnstacked ⟨gBr, fTr⟩
  have hBr : ∀ k : Fin K, Continuous (D.branchSubnets k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hgBr
  have hTr : Continuous D.trunkNet := hfTr
  refine ⟨N, K, hN, hK, y, D, hTr, hBr,
    D.continuous_toContinuousMap_operator hBr hTr y hK₂ V, fun u x ↦ ?_⟩
  simpa [D, sensorDiscretize_def] using hbt u x

/-! ### 3. Two-Layer Chen–Chen Parameterized DON Realization -/

/-- Two-layer Chen–Chen parameterized Deep Operator Network realization
`∑ k : Fin K, ∑ i : Fin M, c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) *
g (⟪ω k, x⟫_ℝ + ζ k)` with scalar activation `g : ℝ → ℝ`. -/
def chenChenDONRealize (g : ℝ → ℝ) {X : Type*} {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin M,
    c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) * g (⟪ω k, x⟫_ℝ + ζ k)

/-- Definitional unfolding of `chenChenDONRealize`. -/
theorem chenChenDONRealize_def (g : ℝ → ℝ) {X : Type*} {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chenChenDONRealize g c ζ θ εCoeff ω y u x =
      ∑ k : Fin K, ∑ i : Fin M,
        c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) * g (⟪ω k, x⟫_ℝ + ζ k) := rfl

@[simp, grind =]
theorem chenChenDONRealize_apply (g : ℝ → ℝ) {X : Type*} {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chenChenDONRealize g c ζ θ εCoeff ω y u x =
      ∑ k : Fin K, ∑ i : Fin M,
        c k i * g (∑ j : Fin N, εCoeff k i j * u (y j) + θ k i) * g (⟪ω k, x⟫_ℝ + ζ k) := rfl

/-- Constructs a `StackedDeepONet N d K` from two-layer Chen–Chen parameters `(c, ζ, θ, εCoeff, ω)`
and activation `g : ℝ → ℝ`, with `k`-th branch sub-network
`uVec ↦ ∑ i : Fin M, c k i * g (∑ j : Fin N, εCoeff k i j * uVec.ofLp j + θ k i)` and `k`-th trunk
component `x ↦ g (⟪ω k, x⟫_ℝ + ζ k)`. -/
def StackedDeepONet.ofChenChenParams (g : ℝ → ℝ) {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d)) :
    StackedDeepONet N d K where
  branchSubnets k uVec :=
    ∑ i : Fin M, c k i * g (∑ j : Fin N, εCoeff k i j * uVec.ofLp j + θ k i)
  trunkNet x := WithLp.toLp 2 fun k ↦ g (⟪ω k, x⟫_ℝ + ζ k)

@[simp, grind =]
theorem StackedDeepONet.branchSubnets_ofChenChenParams (g : ℝ → ℝ) {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (k : Fin K) (uVec : EuclideanSpace ℝ (Fin N)) :
    (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).branchSubnets k uVec =
      ∑ i : Fin M, c k i * g (∑ j : Fin N, εCoeff k i j * uVec.ofLp j + θ k i) := rfl

@[simp, grind =]
theorem StackedDeepONet.trunkNet_ofChenChenParams_ofLp (g : ℝ → ℝ) {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    ((StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).trunkNet x).ofLp k =
      g (⟪ω k, x⟫_ℝ + ζ k) := rfl

/-- **Exact realization identity**: evaluating `StackedDeepONet.ofChenChenParams` on any sensors
`y`, input function `u`, and target point `x` equals `chenChenDONRealize` identically. -/
theorem StackedDeepONet.evalOp_ofChenChenParams_eq (g : ℝ → ℝ) {X : Type*} {d M N K : ℕ}
    (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
    (y : Fin N → X) (u : X → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).evalOp y u x =
      chenChenDONRealize g c ζ θ εCoeff ω y u x := by
  rw [StackedDeepONet.evalOp_eq_sum, chenChenDONRealize_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [branchSubnets_ofChenChenParams, trunkNet_ofChenChenParams_ofLp, Finset.sum_mul]
  rfl

/-- Every branch sub-network of `StackedDeepONet.ofChenChenParams` is continuous when `g` is
continuous. -/
theorem StackedDeepONet.continuous_branchSubnets_ofChenChenParams {g : ℝ → ℝ} (hg : Continuous g)
    {d M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    Continuous ((StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).branchSubnets k) := by
  change Continuous (fun uVec : EuclideanSpace ℝ (Fin N) ↦
    ∑ i : Fin M, c k i * g (∑ j : Fin N, εCoeff k i j *
      (EuclideanSpace.proj (𝕜 := ℝ) j uVec) + θ k i))
  fun_prop

/-- The trunk network of `StackedDeepONet.ofChenChenParams` is continuous when `g` is continuous. -/
theorem StackedDeepONet.continuous_trunkNet_ofChenChenParams {g : ℝ → ℝ} (hg : Continuous g)
    {d M N K : ℕ} (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
    (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d)) :
    Continuous (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).trunkNet := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  exact hg.comp ((continuous_const.inner continuous_id).add continuous_const)

/-! ### 4. Hypothesis Sharpness and Erratum 2 Counterexamples on Genuine Banach Spaces -/

/-- Unit hypercube `[0, 1]^d` embedded in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- `unitCube d` is nonempty (`0 ∈ [0, 1]^d`). -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  let box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : unitCube d = (WithLp.toLp 2) '' box := by
    ext x
    simp only [mem_unitCube_iff, box, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, by rintro ⟨v, hv, rfl⟩ i; exact hv i⟩
  rw [heq]
  exact hbox.image (PiLp.continuous_toLp 2 _)

/-- **Polynomial activation failure on infinite-dimensional Banach spaces (arbitrary spatial
dimension `d ≥ 1`)**: on the infinite-dimensional Banach space `X = C(Set.Icc (0 : ℝ) 1, ℝ)` with
nonempty compact `K₁ = Real.volterraInputSet ⊆ X`, nonempty compact
`K₂ = unitCube d ⊆ EuclideanSpace ℝ (Fin d)` (`0 < d`), and nonempty compact
`V = Real.volterraCompactSet ⊆ C(K₁, ℝ)`, for every polynomial `P : ℝ[X]` there exist a continuous
nonlinear operator `G : V → C(K₂, ℝ)` and `ε₀ > 0` such that no widths `M, N, K : ℕ` (in
particular no positive integers `M, N, K > 0`) and parameters `(c, ζ, θ, εCoeff, ω, y)` achieve
uniform error `< ε₀`. -/
theorem erratum2_polynomial_activation_counterexample (P : ℝ[X]) {d : ℕ} (hd : 0 < d) :
    let X := C(Set.Icc (0 : ℝ) 1, ℝ)
    let K₁ : Set X := Real.volterraInputSet
    let K₂ : Set (EuclideanSpace ℝ (Fin d)) := unitCube d
    let V : Set C(K₁, ℝ) := Real.volterraCompactSet
    ¬ FiniteDimensional ℝ X ∧
      K₁.Nonempty ∧ IsCompact K₁ ∧
      K₂.Nonempty ∧ IsCompact K₂ ∧
      V.Nonempty ∧ IsCompact V ∧
      ∃ (G : V → C(K₂, ℝ)) (ε₀ : ℝ),
        Continuous G ∧ 0 < ε₀ ∧
        ¬ ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
            (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
            (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
            (y : Fin N → K₁),
          ∀ (u : V) (x : K₂),
            |G u x - chenChenDONRealize (fun s ↦ P.eval s) c ζ θ εCoeff ω y
              (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε₀ := by
  intro X K₁ K₂ V
  refine ⟨Real.not_finiteDimensional_continuousMap_Icc_zero_one,
    Real.nonempty_volterraInputSet, Real.isCompact_volterraInputSet,
    nonempty_unitCube d, isCompact_unitCube d,
    Real.nonempty_volterraCompactSet, Real.isCompact_volterraCompactSet, ?_⟩
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp (isCompact_unitCube d)
  let i₀ : Fin d := ⟨0, hd⟩
  let f₁ : K₁ :=
    ⟨Real.volterraInputRay 1, Real.volterraInputRay_mem_volterraInputSet ⟨zero_le_one, le_rfl⟩⟩
  let m : ℕ := P.natDegree + 1
  let basePow : C(K₂, ℝ) :=
    ⟨fun x ↦ ((x : EuclideanSpace ℝ (Fin d)).ofLp i₀) ^ m,
      ((EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.comp continuous_subtype_val).pow m⟩
  let G : V → C(K₂, ℝ) := fun u ↦
    basePow + ContinuousMap.const K₂ (((u : C(K₁, ℝ)) f₁) ^ m)
  have hG_cont : Continuous G := by
    have hconst : Continuous (fun r : ℝ ↦ ContinuousMap.const K₂ r) := by
      have heq : (fun r : ℝ ↦ ContinuousMap.const K₂ r) = fun r : ℝ ↦ r • (1 : C(K₂, ℝ)) := by
        ext r x; simp
      rw [heq]
      exact continuous_id.smul continuous_const
    have hev : Continuous (fun u : V ↦ ((u : C(K₁, ℝ)) f₁) ^ m) :=
      (((continuous_eval_const f₁).comp continuous_subtype_val).pow m)
    exact continuous_const.add (hconst.comp hev)
  obtain ⟨ε₀, hε₀, hlb⟩ := Polynomial.exists_pos_lower_bound_ridgeSubmodule P
  refine ⟨G, ε₀, hG_cont, hε₀, ?_⟩
  rintro ⟨M, N, K, -, -, -, c, ζ, θ, εCoeff, ω, y, happrox⟩
  let u₀ : V :=
    ⟨Real.volterraFunctional 0,
      Real.volterraFunctional_mem_volterraCompactSet ⟨by norm_num, by norm_num⟩⟩
  have hu₀_f₁ : ((u₀ : C(K₁, ℝ)) f₁) ^ m = 0 := by
    have hv0 : Real.volterraFunctional 0 f₁ = 0 := by
      rw [Real.volterraFunctional_apply, zero_mul]
    change (Real.volterraFunctional 0 f₁) ^ m = 0
    rw [hv0, zero_pow (Nat.succ_ne_zero P.natDegree)]
  let h : ℝ → ℝ := Real.ridgeComb (fun s ↦ P.eval s)
    (fun k : Fin K ↦ ∑ i : Fin M,
      c k i * P.eval (∑ j : Fin N, εCoeff k i j * (u₀ : C(K₁, ℝ)) (y j) + θ k i))
    (fun k : Fin K ↦ (ω k).ofLp i₀) ζ
  obtain ⟨-, hge⟩ := hlb h (Real.ridgeComb_mem_ridgeSubmodule _ _ _ _)
  have hlt_all : ∀ t : Set.Icc (0 : ℝ) 1, |(t : ℝ) ^ m - h (t : ℝ)| < ε₀ := fun t ↦ by
    classical
    let xt : K₂ := ⟨WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then (t : ℝ) else 0), fun i ↦ by
      change (if i = i₀ then (t : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
      split_ifs
      · exact t.2
      · exact ⟨le_rfl, zero_le_one⟩⟩
    have hGu₀ : G u₀ xt = (t : ℝ) ^ m := by
      change ((xt : EuclideanSpace ℝ (Fin d)).ofLp i₀) ^ m + ((u₀ : C(K₁, ℝ)) f₁) ^ m = (t : ℝ) ^ m
      rw [hu₀_f₁, add_zero]
      simp [xt]
    have hnet : chenChenDONRealize (fun s ↦ P.eval s) c ζ θ εCoeff ω y
        (u₀ : C(K₁, ℝ)) (xt : EuclideanSpace ℝ (Fin d)) = h (t : ℝ) := by
      simp only [chenChenDONRealize_apply, h, Real.ridgeComb_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hdot : (∑ l : Fin d, (if l = i₀ then (t : ℝ) else 0) * (ω k).ofLp l) =
          (ω k).ofLp i₀ * (t : ℝ) := by
        rw [Finset.sum_eq_single i₀
          (fun l _ hne ↦ by simp [hne])
          (fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀)]
        simp [mul_comm]
      simpa [xt] using hdot
    have hpt := happrox u₀ xt
    rwa [hGu₀, hnet] at hpt
  have herr_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ |(t : ℝ) ^ m - h (t : ℝ)|) := by
    have hh_cont : Continuous h := Real.continuous_ridgeComb P.continuous _ _ _
    exact ((continuous_subtype_val.pow m).sub (hh_cont.comp continuous_subtype_val)).abs
  have hIcc_ne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, Set.mem_univ _⟩
  obtain ⟨t_max, -, ht_max⟩ := isCompact_univ.exists_isMaxOn hIcc_ne herr_cont.continuousOn
  have hsup_le : sSup (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ |(t : ℝ) ^ m - h (t : ℝ)|) ≤
      |(t_max : ℝ) ^ m - h (t_max : ℝ)| :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht_max (Set.mem_univ t))
  linarith [hlt_all t_max]

/-- **Scalar one-dimensional (`K₂ ⊆ ℝ`) polynomial activation failure**: on the
infinite-dimensional Banach space `X = C(Set.Icc (0 : ℝ) 1, ℝ)` with nonempty compact
`K₁ = Real.volterraInputSet`, scalar `K₂ = Set.Icc (0 : ℝ) 1 ⊆ ℝ`, and nonempty compact
`V = Real.volterraCompactSet`, for every polynomial `P : ℝ[X]` there exist a continuous operator
`G : V → C(K₂, ℝ)` and `ε₀ > 0` such that no `M, N, K > 0` and scalar parameters
`(c, ζ, θ, εCoeff, ω : Fin K → ℝ, y)` achieve uniform error `< ε₀`. -/
theorem erratum2_polynomial_activation_counterexample_oneDim (P : ℝ[X]) :
    let X := C(Set.Icc (0 : ℝ) 1, ℝ)
    let K₁ : Set X := Real.volterraInputSet
    let K₂ : Set ℝ := Set.Icc (0 : ℝ) 1
    let V : Set C(K₁, ℝ) := Real.volterraCompactSet
    ¬ FiniteDimensional ℝ X ∧
      K₁.Nonempty ∧ IsCompact K₁ ∧
      K₂.Nonempty ∧ IsCompact K₂ ∧
      V.Nonempty ∧ IsCompact V ∧
      ∃ (G : V → C(K₂, ℝ)) (ε₀ : ℝ),
        Continuous G ∧ 0 < ε₀ ∧
        ¬ ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
            (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
            (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → ℝ) (y : Fin N → K₁),
          ∀ (u : V) (x : K₂),
            |G u x - ∑ k : Fin K, ∑ i : Fin M,
              c k i * P.eval (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
                P.eval (ω k * (x : ℝ) + ζ k)| < ε₀ := by
  intro X K₁ K₂ V
  obtain ⟨hinf, hK₁_ne, hK₁_c, -, -, hV_ne, hV_c, G₁, ε₀, hG₁_cont, hε₀, hno⟩ :=
    erratum2_polynomial_activation_counterexample P Nat.one_pos
  have hK₂_ne : K₂.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let emb : C(K₂, unitCube 1) :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℝ)), fun _ ↦ x.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_subtype_val)) _ }
  have : CompactSpace K₂ := inferInstance
  have : CompactSpace (unitCube 1) := isCompact_iff_compactSpace.mp (isCompact_unitCube 1)
  let G : V → C(K₂, ℝ) := fun u ↦ (G₁ u).comp emb
  have hG_cont : Continuous G :=
    (ContinuousMap.continuous_precomp emb).comp hG₁_cont
  refine ⟨hinf, hK₁_ne, hK₁_c, hK₂_ne, isCompact_Icc, hV_ne, hV_c, G, ε₀, hG_cont, hε₀, ?_⟩
  rintro ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, happrox⟩
  refine hno ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff,
    fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω k), y, fun u z ↦ ?_⟩
  let x : K₂ := ⟨(z : EuclideanSpace ℝ (Fin 1)).ofLp 0, z.2 0⟩
  have hemb_x : emb x = z := by
    ext i; fin_cases i; rfl
  have hGz : G₁ u z = G u x := by
    change G₁ u z = G₁ u (emb x)
    rw [hemb_x]
  have hinner : ∀ k : Fin K,
      ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ ω k), (z : EuclideanSpace ℝ (Fin 1))⟫_ℝ =
        ω k * (x : ℝ) := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, x, mul_comm]
  rw [hGz, chenChenDONRealize_apply]
  simpa [hinner] using happrox u x

/-- **Quantitative approximation lower bound (`ε₀ = 1 / 2`) for constant activations**: for every
constant activation `t ↦ c₀` and dimension `d ≥ 1`, on the infinite-dimensional Banach space
`X = C(Set.Icc (0 : ℝ) 1, ℝ)` with `K₁ = Real.volterraInputSet`, `K₂ = unitCube d`, and
`V = Real.volterraCompactSet`, the continuous operator `G(u)(x) = x_0` cannot be approximated
within `1 / 2` by any `chenChenDONRealize (fun _ ↦ c₀)` network. -/
theorem erratum2_constant_activation_counterexample (c₀ : ℝ) {d : ℕ} (hd : 0 < d) :
    let X := C(Set.Icc (0 : ℝ) 1, ℝ)
    let K₁ : Set X := Real.volterraInputSet
    let K₂ : Set (EuclideanSpace ℝ (Fin d)) := unitCube d
    let V : Set C(K₁, ℝ) := Real.volterraCompactSet
    let G : V → C(K₂, ℝ) := fun _ ↦
      ⟨fun x ↦ (x : EuclideanSpace ℝ (Fin d)).ofLp (⟨0, hd⟩ : Fin d),
        (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hd⟩ : Fin d)).continuous.comp continuous_subtype_val⟩
    Continuous G ∧
      ¬ ∃ (M N K : ℕ) (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
          (y : Fin N → K₁),
        ∀ (u : V) (x : K₂),
          |G u x - chenChenDONRealize (fun _ ↦ c₀) c ζ θ εCoeff ω y
            (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < 1 / 2 := by
  intro X K₁ K₂ V G
  refine ⟨continuous_const, fun hex ↦ ?_⟩
  let u₀ : V :=
    ⟨Real.volterraFunctional 0,
      Real.volterraFunctional_mem_volterraCompactSet ⟨by norm_num, by norm_num⟩⟩
  let x₀ : K₂ := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : K₂ := ⟨WithLp.toLp 2 (fun _ : Fin d ↦ 1), fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
  have hsep : 2 * (1 / 2 : ℝ) ≤ |G u₀ x₀ - G u₀ x₁| := by
    change 2 * (1 / 2 : ℝ) ≤ |(0 : ℝ) - 1|
    norm_num
  exact Real.not_exists_const_operator_approx G c₀ u₀ x₀ x₁ hsep hex

/-- **Empty sensor-domain obstruction**: on any topological space `X` (in particular any Banach
space `X`), `K₁ = ∅` is compact, `K₂ = unitCube d` is nonempty and compact,
`V = Set.univ ⊆ C(K₁, ℝ)` is nonempty and compact, `G = 0 : V → C(K₂, ℝ)` is continuous, and
`Real.tanh` is Tauber–Wiener, yet no positive integer `N > 0` can admit a sensor tuple
`y : Fin N → K₁`. -/
theorem erratum2_empty_sensor_domain_obstruction (X : Type*) [TopologicalSpace X] (d : ℕ) :
    let K₁ : Set X := ∅
    let K₂ : Set (EuclideanSpace ℝ (Fin d)) := unitCube d
    let V : Set C(K₁, ℝ) := Set.univ
    let G : V → C(K₂, ℝ) := fun _ ↦ ContinuousMap.const K₂ 0
    IsCompact K₁ ∧ K₂.Nonempty ∧ IsCompact K₂ ∧ V.Nonempty ∧ IsCompact V ∧
      Continuous G ∧ Real.IsTauberWiener Real.tanh ∧
      ¬ ∃ (N : ℕ) (_ : 0 < N), Nonempty (Fin N → K₁) := by
  intro K₁ K₂ V G
  have hV_comp : IsCompact V := by
    have : Subsingleton C(K₁, ℝ) := ⟨fun f g ↦ by ext x; exact False.elim x.2⟩
    exact Set.Subsingleton.isCompact Set.subsingleton_of_subsingleton
  refine ⟨isCompact_empty, nonempty_unitCube d, isCompact_unitCube d,
    ⟨0, Set.mem_univ 0⟩, hV_comp, continuous_const, Real.isTauberWiener_tanh, ?_⟩
  rintro ⟨N, hN, ⟨y⟩⟩
  exact (y ⟨0, hN⟩).2

/-! ### 5. Sharp Repaired DON Universal Approximation Theorems and Neural Activations -/

/-- **Sharp Repaired Deep Operator Network Universal Approximation Theorem** (`d`-dimensional
output domain `K₂ ⊆ EuclideanSpace ℝ (Fin d)`): for any Tauber–Wiener activation `g : ℝ → ℝ`
(continuous or discontinuous, bounded or unbounded), topological space `X` (in particular any
Banach space `X`), nonempty `K₁ ⊆ X`, compact `K₂ ⊆ EuclideanSpace ℝ (Fin d)`, compact
`V ⊆ C(K₁, ℝ)`, continuous operator `G : V → C(K₂, ℝ)`, and `ε > 0`, there exist positive integers
`M, N, K > 0`, constants `c, ζ, θ, εCoeff`, frequency vectors
`ω : Fin K → EuclideanSpace ℝ (Fin d)`, and sensor points `y : Fin N → K₁` such that both
`chenChenDONRealize` and the stacked DeepONet `StackedDeepONet.ofChenChenParams` uniformly
approximate `G` within `ε` on `V × K₂` (both pointwise and in `sSup`). -/
theorem don_universal_approx {g : ℝ → ℝ} (hg : Real.IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} (hK₁ : K₁.Nonempty) {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁),
      (∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize g c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      (∀ (u : V) (x : K₂),
        |G u x - (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).evalOp y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      BddAbove (Set.range fun ux : V × K₂ ↦
        |G ux.1 ux.2 - chenChenDONRealize g c ζ θ εCoeff ω y
          (ux.1 : C(K₁, ℝ)) (ux.2 : EuclideanSpace ℝ (Fin d))|) ∧
      sSup (Set.range fun ux : V × K₂ ↦
        |G ux.1 ux.2 - chenChenDONRealize g c ζ θ εCoeff ω y
          (ux.1 : C(K₁, ℝ)) (ux.2 : EuclideanSpace ℝ (Fin d))|) < ε := by
  obtain ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hpt, hbdd, hsup⟩ :=
    hg.exists_pos_operator_approx hK₁ hK₂ hV hG hε
  refine ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hpt, fun u x ↦ ?_, hbdd, hsup⟩
  rw [StackedDeepONet.evalOp_ofChenChenParams_eq]
  exact hpt u x

/-- **Continuous-norm DON Universal Approximation Theorem**: when `g` is both continuous and
Tauber–Wiener and `K₂` is compact (`[CompactSpace K₂]`), `StackedDeepONet.ofChenChenParams`
defines a continuous operator `V → C(K₂, ℝ)` achieving both pointwise `chenChenDONRealize` error
`< ε` on `V × K₂` and uniform `C(K₂, ℝ)` norm error `‖G u - D.toContinuousMap … u‖ < ε` for every
`u ∈ V`. -/
theorem don_universal_approx_continuous_norm {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg : Real.IsTauberWiener g) {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K₂]
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁)
      (hTr : Continuous (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).trunkNet),
      Continuous (fun u : V ↦
        (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))) ∧
      (∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize g c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      (∀ u : V,
        ‖G u - (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))‖ < ε) := by
  have hK₂ : IsCompact K₂ := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hcc, hdon, -, -⟩ :=
    don_universal_approx hg hK₁ hK₂ hV hG hε
  let D := StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω
  let hTr := StackedDeepONet.continuous_trunkNet_ofChenChenParams hg_cont c ζ θ εCoeff ω
  have hBr : ∀ k : Fin K, Continuous (D.branchSubnets k) :=
    StackedDeepONet.continuous_branchSubnets_ofChenChenParams hg_cont c ζ θ εCoeff ω
  refine ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hTr,
    D.continuous_toContinuousMap_operator hBr hTr y hK₂ V, hcc, fun u ↦ ?_⟩
  refine (ContinuousMap.norm_lt_iff _ hε).mpr fun x ↦ ?_
  simpa [Real.norm_eq_abs, D] using hdon u x

/-- **General-`K₁` DON Universal Approximation Theorem** (allowing empty `K₁`, retaining `0 < M`
and `0 < K` with `N : ℕ`): removes the `K₁.Nonempty` requirement by permitting `N = 0` when
`K₁ = ∅`. -/
theorem don_universal_approx_allow_empty {g : ℝ → ℝ} (hg : Real.IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))} (hK₂ : IsCompact K₂)
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁),
      ∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize g c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε := by
  obtain ⟨M, N, K, hM, hK, c, ζ, θ, εCoeff, ω, y, hpt, -, -⟩ :=
    hg.exists_operator_approx hK₂ hV hG hε
  exact ⟨M, N, K, hM, hK, c, ζ, θ, εCoeff, ω, y, hpt⟩

/-- **One-Dimensional (`d = 1`, `K₂ ⊆ ℝ`) Deep Operator Network Universal Approximation Theorem**:
specializes universal operator approximation to scalar output domains `K₂ ⊆ ℝ` with scalar trunk
arguments `ω k * x + ζ k` (`ω : Fin K → ℝ`, `x ∈ K₂`) while simultaneously providing the
corresponding `StackedDeepONet N 1 K` realization. -/
theorem don_universal_approx_oneDim {g : ℝ → ℝ} (hg : Real.IsTauberWiener g)
    {X : Type*} [TopologicalSpace X] {K₁ : Set X} (hK₁ : K₁.Nonempty)
    {K₂ : Set ℝ} (hK₂ : IsCompact K₂) {V : Set C(K₁, ℝ)} (hV : IsCompact V)
    {G : V → C(K₂, ℝ)} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → ℝ) (y : Fin N → K₁),
      (∀ (u : V) (x : K₂),
        |G u x - ∑ k : Fin K, ∑ i : Fin M,
          c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
            g (ω k * (x : ℝ) + ζ k)| < ε) ∧
      (∀ (u : V) (x : K₂),
        |G u x - (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff
          (fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω k))).evalOp y (u : C(K₁, ℝ))
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℝ)))| < ε) := by
  let toEuc : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  have htoEuc : Continuous toEuc :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  let K₂' : Set (EuclideanSpace ℝ (Fin 1)) := {z | z.ofLp 0 ∈ K₂}
  have hK₂'_eq : K₂' = toEuc '' K₂ := by
    ext z
    simp only [K₂', toEuc, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun hz ↦ ⟨z.ofLp 0, hz, by ext i; fin_cases i; rfl⟩,
      by rintro ⟨t, ht, rfl⟩; exact ht⟩
  have hK₂'_comp : IsCompact K₂' := hK₂'_eq ▸ hK₂.image htoEuc
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂
  have : CompactSpace K₂' := isCompact_iff_compactSpace.mp hK₂'_comp
  let projK₂ : C(K₂', K₂) :=
    { toFun := fun z ↦ ⟨(z : EuclideanSpace ℝ (Fin 1)).ofLp 0, z.2⟩
      continuous_toFun := Continuous.subtype_mk
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val) _ }
  let G' : V → C(K₂', ℝ) := fun u ↦ (G u).comp projK₂
  have hG'_cont : Continuous G' := (ContinuousMap.continuous_precomp projK₂).comp hG
  obtain ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ωVec, y, hpt, -, -, -⟩ :=
    don_universal_approx hg hK₁ hK₂'_comp hV hG'_cont hε
  let ω : Fin K → ℝ := fun k ↦ (ωVec k).ofLp 0
  have hscalar : ∀ (u : V) (x : K₂),
      |G u x - ∑ k : Fin K, ∑ i : Fin M,
        c k i * g (∑ j : Fin N, εCoeff k i j * (u : C(K₁, ℝ)) (y j) + θ k i) *
          g (ω k * (x : ℝ) + ζ k)| < ε := fun u x ↦ by
    let zx : K₂' := ⟨toEuc (x : ℝ), x.2⟩
    have hG_eq : G' u zx = G u x := rfl
    have hinner : ∀ k : Fin K,
        ⟪ωVec k, (zx : EuclideanSpace ℝ (Fin 1))⟫_ℝ = ω k * (x : ℝ) := fun k ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [zx, toEuc, dotProduct, ω, mul_comm]
    have h0 := hpt u zx
    rw [hG_eq, chenChenDONRealize_apply] at h0
    simpa [hinner] using h0
  refine ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hscalar, fun u x ↦ ?_⟩
  rw [StackedDeepONet.evalOp_ofChenChenParams_eq, chenChenDONRealize_apply]
  have hinner : ∀ k : Fin K,
      ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ ω k),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (x : ℝ))⟫_ℝ = ω k * (x : ℝ) := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simpa [hinner] using hscalar u x

/-! ### 6. Concrete Neural Network Activations and Infinite-Dimensional Volterra Witness -/

/-- Standard logistic sigmoid activation `σ(t) = (1 + exp (-t))⁻¹`. -/
def logisticSigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Definitional unfolding of `logisticSigmoid`. -/
theorem logisticSigmoid_def : logisticSigmoid = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := rfl

@[grind =]
theorem logisticSigmoid_apply (t : ℝ) : logisticSigmoid t = (1 + Real.exp (-t))⁻¹ := rfl

/-- `logisticSigmoid` is strictly positive on all of `ℝ`. -/
theorem logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t :=
  inv_pos.mpr (by positivity)

/-- `logisticSigmoid` is strictly bounded above by `1` on all of `ℝ`. -/
theorem logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])

@[simp]
theorem logisticSigmoid_zero : logisticSigmoid 0 = 1 / 2 := by
  rw [logisticSigmoid_apply, neg_zero, Real.exp_zero]
  norm_num

open scoped ContDiff in
/-- `logisticSigmoid` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_logisticSigmoid : ContDiff ℝ ∞ logisticSigmoid := by
  rw [logisticSigmoid_def]
  exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv
    fun t ↦ (by positivity : (0 : ℝ) < 1 + Real.exp (-t)).ne'

/-- `logisticSigmoid` is a Tauber–Wiener activation function (`Real.IsTauberWiener`). -/
theorem isTauberWiener_logisticSigmoid : Real.IsTauberWiener logisticSigmoid := by
  refine Real.isTauberWiener_of_contDiff_bounded_nonconstant contDiff_logisticSigmoid
    ⟨1, fun t ↦ ?_⟩ ⟨0, 1, ?_⟩
  · rw [abs_of_pos (logisticSigmoid_pos t)]
    exact (logisticSigmoid_lt_one t).le
  · rw [logisticSigmoid_zero, logisticSigmoid_apply]
    intro heq
    have hexp : Real.exp (-1) = Real.exp 0 := by
      have h1 : 1 + Real.exp (-1) = 2 := by
        have hpos : (0 : ℝ) < 1 + Real.exp (-1) := by positivity
        field_simp at heq
        linarith
      rw [Real.exp_zero]
      linarith
    have hneg := Real.exp_injective hexp
    norm_num at hneg

/-- Concrete DON universal approximation theorem for `Real.tanh`, yielding a continuous operator
`V → C(K₂, ℝ)` with both pointwise `chenChenDONRealize` error `< ε` and `C(K₂, ℝ)` uniform norm
error `< ε`. -/
theorem don_universal_approx_tanh {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K₂]
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁)
      (hTr : Continuous (StackedDeepONet.ofChenChenParams Real.tanh c ζ θ εCoeff ω).trunkNet),
      Continuous (fun u : V ↦
        (StackedDeepONet.ofChenChenParams Real.tanh c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))) ∧
      (∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize Real.tanh c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      (∀ u : V,
        ‖G u - (StackedDeepONet.ofChenChenParams Real.tanh c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))‖ < ε) :=
  don_universal_approx_continuous_norm (Real.contDiff_tanh (n := (0 : ℕ))).continuous
    Real.isTauberWiener_tanh hK₁ hV hG hε

/-- Concrete DON universal approximation theorem for `Real.relu`, yielding a continuous operator
`V → C(K₂, ℝ)` with both pointwise `chenChenDONRealize` error `< ε` and `C(K₂, ℝ)` uniform norm
error `< ε`. -/
theorem don_universal_approx_relu {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K₂]
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁)
      (hTr : Continuous (StackedDeepONet.ofChenChenParams Real.relu c ζ θ εCoeff ω).trunkNet),
      Continuous (fun u : V ↦
        (StackedDeepONet.ofChenChenParams Real.relu c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))) ∧
      (∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize Real.relu c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      (∀ u : V,
        ‖G u - (StackedDeepONet.ofChenChenParams Real.relu c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))‖ < ε) :=
  don_universal_approx_continuous_norm Real.continuous_relu Real.isTauberWiener_relu
    hK₁ hV hG hε

/-- Concrete DON universal approximation theorem for `Real.exp`, yielding a continuous operator
`V → C(K₂, ℝ)` with both pointwise `chenChenDONRealize` error `< ε` and `C(K₂, ℝ)` uniform norm
error `< ε`. -/
theorem don_universal_approx_exp {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K₂]
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁)
      (hTr : Continuous (StackedDeepONet.ofChenChenParams Real.exp c ζ θ εCoeff ω).trunkNet),
      Continuous (fun u : V ↦
        (StackedDeepONet.ofChenChenParams Real.exp c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))) ∧
      (∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize Real.exp c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      (∀ u : V,
        ‖G u - (StackedDeepONet.ofChenChenParams Real.exp c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))‖ < ε) :=
  don_universal_approx_continuous_norm Real.continuous_exp Real.isTauberWiener_exp
    hK₁ hV hG hε

/-- Concrete DON universal approximation theorem for `logisticSigmoid`, yielding a continuous
operator `V → C(K₂, ℝ)` with both pointwise `chenChenDONRealize` error `< ε` and `C(K₂, ℝ)`
uniform norm error `< ε`. -/
theorem don_universal_approx_logisticSigmoid {X : Type*} [TopologicalSpace X] {K₁ : Set X}
    (hK₁ : K₁.Nonempty) {d : ℕ} {K₂ : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K₂]
    {V : Set C(K₁, ℝ)} (hV : IsCompact V) {G : V → C(K₂, ℝ)} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
      (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
      (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin d))
      (y : Fin N → K₁)
      (hTr : Continuous
        (StackedDeepONet.ofChenChenParams logisticSigmoid c ζ θ εCoeff ω).trunkNet),
      Continuous (fun u : V ↦
        (StackedDeepONet.ofChenChenParams logisticSigmoid c ζ θ εCoeff ω).toContinuousMap hTr y K₂
          (u : C(K₁, ℝ))) ∧
      (∀ (u : V) (x : K₂),
        |G u x - chenChenDONRealize logisticSigmoid c ζ θ εCoeff ω y
          (u : C(K₁, ℝ)) (x : EuclideanSpace ℝ (Fin d))| < ε) ∧
      (∀ u : V,
        ‖G u - (StackedDeepONet.ofChenChenParams logisticSigmoid c ζ θ εCoeff ω).toContinuousMap
          hTr y K₂ (u : C(K₁, ℝ))‖ < ε) :=
  don_universal_approx_continuous_norm contDiff_logisticSigmoid.continuous
    isTauberWiener_logisticSigmoid hK₁ hV hG hε

/-- **Infinite-dimensional Banach Volterra DON benchmark witness**: verifies joint intended-domain
satisfiability of `don_universal_approx` on the infinite-dimensional Banach space
`X = C(Set.Icc (0 : ℝ) 1, ℝ)` (`¬ FiniteDimensional ℝ X`), nonempty compact
`K₁ = Real.volterraInputSet`, nonempty compact `K₂ = Real.unitIntervalFin1`, nonempty compact
`V = Real.volterraCompactSet`, and the `2`-Lipschitz strictly nonlinear Volterra integral operator
`Real.volterraOperator` (`G(u₁ + (-u₁)) = 0 ≠ 2/3 = G(u₁) + G(-u₁)`), proving simultaneous
`StackedDeepONet` and `chenChenDONRealize` approximation `< ε` for `Real.tanh`, `Real.relu`,
`Real.exp`, `logisticSigmoid`, and discontinuous `Real.heavisideStep`. -/
theorem don_volterra_banach_witness {ε : ℝ} (hε : 0 < ε) :
    have : CompactSpace Real.volterraInputSet :=
      isCompact_iff_compactSpace.mp Real.isCompact_volterraInputSet
    have : CompactSpace Real.unitIntervalFin1 :=
      isCompact_iff_compactSpace.mp Real.isCompact_unitIntervalFin1
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      Real.volterraInputSet.Nonempty ∧ IsCompact Real.volterraInputSet ∧
      Real.unitIntervalFin1.Nonempty ∧ IsCompact Real.unitIntervalFin1 ∧
      Real.volterraCompactSet.Nonempty ∧ IsCompact Real.volterraCompactSet ∧
      LipschitzWith 2 Real.volterraOperator ∧
      (∃ (u₁ u₂ : C(Real.volterraInputSet, ℝ)) (hu₁ : u₁ ∈ Real.volterraCompactSet)
        (hu₂ : u₂ ∈ Real.volterraCompactSet) (hu₁₂ : u₁ + u₂ ∈ Real.volterraCompactSet),
        Real.volterraOperator ⟨u₁ + u₂, hu₁₂⟩ ≠
          Real.volterraOperator ⟨u₁, hu₁⟩ + Real.volterraOperator ⟨u₂, hu₂⟩) ∧
      (∀ g ∈ ({Real.tanh, Real.relu, Real.exp, logisticSigmoid, Real.heavisideStep} :
          Set (ℝ → ℝ)),
        ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
          (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
          (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
          (y : Fin N → Real.volterraInputSet),
          (∀ (u : Real.volterraCompactSet) (x : Real.unitIntervalFin1),
            |Real.volterraOperator u x -
              (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).evalOp y
                (u : C(Real.volterraInputSet, ℝ))
                (x : EuclideanSpace ℝ (Fin 1))| < ε) ∧
          (∀ (u : Real.volterraCompactSet) (x : Real.unitIntervalFin1),
            |Real.volterraOperator u x - chenChenDONRealize g c ζ θ εCoeff ω y
              (u : C(Real.volterraInputSet, ℝ))
              (x : EuclideanSpace ℝ (Fin 1))| < ε)) := by
  intro _ _
  obtain ⟨hu₁, hneg, hsum, -, -, -, hne⟩ := Real.volterraOperator_nonadditive
  refine ⟨Real.not_finiteDimensional_continuousMap_Icc_zero_one,
    Real.nonempty_volterraInputSet, Real.isCompact_volterraInputSet,
    Real.nonempty_unitIntervalFin1, Real.isCompact_unitIntervalFin1,
    Real.nonempty_volterraCompactSet, Real.isCompact_volterraCompactSet,
    Real.lipschitzWith_volterraOperator,
    ⟨Real.volterraFunctional 1, -Real.volterraFunctional 1, hu₁, hneg, hsum, hne⟩, ?_⟩
  have hrun : ∀ {g : ℝ → ℝ}, Real.IsTauberWiener g →
      ∃ (M N K : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : 0 < K)
        (c : Fin K → Fin M → ℝ) (ζ : Fin K → ℝ) (θ : Fin K → Fin M → ℝ)
        (εCoeff : Fin K → Fin M → Fin N → ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 1))
        (y : Fin N → Real.volterraInputSet),
        (∀ (u : Real.volterraCompactSet) (x : Real.unitIntervalFin1),
          |Real.volterraOperator u x -
            (StackedDeepONet.ofChenChenParams g c ζ θ εCoeff ω).evalOp y
              (u : C(Real.volterraInputSet, ℝ))
              (x : EuclideanSpace ℝ (Fin 1))| < ε) ∧
        (∀ (u : Real.volterraCompactSet) (x : Real.unitIntervalFin1),
          |Real.volterraOperator u x - chenChenDONRealize g c ζ θ εCoeff ω y
            (u : C(Real.volterraInputSet, ℝ))
            (x : EuclideanSpace ℝ (Fin 1))| < ε) := fun hg ↦ by
    obtain ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hcc, hdon, -, -⟩ :=
      don_universal_approx hg Real.nonempty_volterraInputSet Real.isCompact_unitIntervalFin1
        Real.isCompact_volterraCompactSet Real.continuous_volterraOperator hε
    exact ⟨M, N, K, hM, hN, hK, c, ζ, θ, εCoeff, ω, y, hdon, hcc⟩
  rintro g (rfl | rfl | rfl | rfl | rfl)
  · exact hrun Real.isTauberWiener_tanh
  · exact hrun Real.isTauberWiener_relu
  · exact hrun Real.isTauberWiener_exp
  · exact hrun isTauberWiener_logisticSigmoid
  · exact hrun Real.isTauberWiener_heavisideStep

end Papers.arxiv_2308_14188

end
