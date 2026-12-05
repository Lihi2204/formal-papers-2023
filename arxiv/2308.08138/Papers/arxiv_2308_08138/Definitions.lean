module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Behavioral.FundamentalLemma
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.OnlineConvex.ProjectedOGD
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Matrix

/-!
# Problem Formulation, Perturbation Controllers, Online Algorithms, and Hankel Lemma

This module formalizes the foundational definitions, standing assumptions, online algorithms, and
Hankel trajectory representation for data-driven adversarial online control of unknown discrete-time
linear time-invariant (LTI) systems:

1. **System dynamics, stability, and standing assumptions**: discrete-time LTI matrices
   `LTIMatrices`, $(\kappa, \rho)$-exponential stability `ExpStable`, Euclidean vector norm
   `euclideanVecNorm`, controllability and stability (`IsControllableStable`), bounded
   adversarial disturbances (`IsBoundedDisturbance`), convex Lipschitz-gradient adversarial costs
   (`IsAdversarialConvexCost`), and finite-horizon policy regret (`policyRegret`).
2. **Disturbance-action and accumulated disturbance-action controllers**: disturbance-action
   control `dacControl`, accumulated disturbance `accDisturbance` with its norm bound and state
   decomposition `noisyState_eq_cleanState_add_accDisturbance`, accumulated disturbance-action
   control `adacControl` and open-loop ADAC trajectories (`adacPolicyControl`, `adacPolicyState`),
   convex bounded controller sets (`IsConvexControllerSet`), and horizon regimes
   (`IsHorizonRegime`).
3. **Hankel predictor, online algorithms, and trajectory characterization**: stacked Hankel matrix
   `hankelStackedUI` and minimum-norm linear predictor `hankelPredictor`, Algorithms 1–4
   (`accNoiseAlg`, `piTrajAlg`, `cleanTrajADACPolicy`, `etcADACPolicy`), and the Hankel
   trajectory equivalence (`exists_blockHankel_sol_of_trajectory` and
   `trajectory_iff_blockHankel_and_accDisturbance`).

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Matrix Optimization
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. LTI Dynamics, Stability, Norms, and Standing Assumptions -/

section SystemAndAssumptions

/-- State transition matrix $A \in \mathbb{R}^{n \times n}$ and input matrix
$B \in \mathbb{R}^{n \times m}$ of a discrete-time linear time-invariant (LTI) system
$x_{t+1} = A x_t + B u_t + w_t$. -/
@[ext]
structure LTIMatrices (n m : ℕ) where
  /-- State transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix $B \in \mathbb{R}^{n \times m}$. -/
  B : Matrix (Fin n) (Fin m) ℝ

/-- A matrix $A \in \mathbb{R}^{n \times n}$ is $(\kappa, \rho)$-exponentially stable if
$\kappa > 0$, $0 < \rho < 1$, and $\|A^k\| \le \kappa \rho^k$ for all $k \ge 1$. -/
def ExpStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (κ ρ : ℝ) : Prop :=
  0 < κ ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, 1 ≤ k → ‖A ^ k‖ ≤ κ * ρ ^ k

/-- Defining proposition for `ExpStable`. -/
theorem expStable_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (κ ρ : ℝ) :
    ExpStable A κ ρ =
      (0 < κ ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k : ℕ, 1 ≤ k → ‖A ^ k‖ ≤ κ * ρ ^ k) := rfl

lemma ExpStable.kappa_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ ρ : ℝ}
    (h : ExpStable A κ ρ) : 0 < κ := h.1

lemma ExpStable.rho_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ ρ : ℝ}
    (h : ExpStable A κ ρ) : 0 < ρ := h.2.1

lemma ExpStable.rho_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ ρ : ℝ}
    (h : ExpStable A κ ρ) : ρ < 1 := h.2.2.1

/-- When $1 \le \kappa$, $(\kappa, \rho)$-exponential stability implies
$\|A^k\| \le \kappa \rho^k$ for every $k \in \mathbb{N}$ including $k = 0$. -/
theorem ExpStable.norm_pow_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {κ ρ : ℝ}
    (h : ExpStable A κ ρ) (hκ : 1 ≤ κ) (k : ℕ) : ‖A ^ k‖ ≤ κ * ρ ^ k := by
  cases k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact Matrix.l2_opNorm_one_le.trans hκ
  | succ k => exact h.2.2.2 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- Specialization of `ExpStable.norm_pow_le` to $\kappa = 1$: $\|A^k\| \le \rho^k$ for all
$k \in \mathbb{N}$. -/
theorem ExpStable.norm_pow_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (h : ExpStable A 1 ρ) (k : ℕ) : ‖A ^ k‖ ≤ ρ ^ k := by
  simpa using h.norm_pow_le le_rfl k

/-- Euclidean $\ell^2$-norm $\|v\|_2$ on $\mathbb{R}^d$. -/
noncomputable def euclideanVecNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

/-- Definitional unfolding of `euclideanVecNorm`. -/
theorem euclideanVecNorm_def {d : ℕ} (v : Fin d → ℝ) :
    euclideanVecNorm v = ‖WithLp.toLp 2 v‖ := rfl

@[simp]
lemma euclideanVecNorm_zero {d : ℕ} : euclideanVecNorm (0 : Fin d → ℝ) = 0 := by
  simp [euclideanVecNorm]

@[simp]
lemma euclideanVecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclideanVecNorm v := norm_nonneg _

@[simp]
lemma euclideanVecNorm_mulVec_le {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (v : Fin c → ℝ) :
    euclideanVecNorm (A *ᵥ v) ≤ ‖A‖ * euclideanVecNorm v :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 v)

lemma euclideanVecNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    euclideanVecNorm (u + v) ≤ euclideanVecNorm u + euclideanVecNorm v :=
  norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma euclideanVecNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    euclideanVecNorm (u - v) ≤ euclideanVecNorm u + euclideanVecNorm v :=
  norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

lemma euclideanVecNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    euclideanVecNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, euclideanVecNorm (f i) := by
  have htoLp : WithLp.toLp 2 (∑ i ∈ s, f i) = ∑ i ∈ s, WithLp.toLp 2 (f i) := by ext j; simp
  rw [euclideanVecNorm_def, htoLp]
  exact norm_sum_le s fun i ↦ WithLp.toLp 2 (f i)

lemma abs_apply_le_euclideanVecNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ euclideanVecNorm v :=
  PiLp.norm_apply_le (WithLp.toLp 2 v) i

/-- Assumption 1: $(A, B)$ is controllable and $A$ is $(1, \rho)$-exponentially stable. -/
def IsControllableStable {n m : ℕ} (lti : LTIMatrices n m) (ρ : ℝ) : Prop :=
  Matrix.IsControllable lti.A lti.B ∧ ExpStable lti.A 1 ρ

/-- Assumption 2: the adversarial disturbances satisfy $\|w_t\|_2 \le \varepsilon$ for all
$t \in \mathbb{N}$ with $\varepsilon \ge 0$. -/
def IsBoundedDisturbance {n : ℕ} (w : ℕ → Fin n → ℝ) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ t : ℕ, euclideanVecNorm (w t) ≤ ε

/-- Assumption 3: at every step $t \in \mathbb{N}$, $(u, x) \mapsto c_t(u, x)$ is nonnegative,
convex, and differentiable on $\mathbb{R}^{m+n}$ equipped with the joint Euclidean $\ell^2$-norm,
with Fréchet derivative norm bounded by $G > 0$. -/
def IsAdversarialConvexCost {n m : ℕ}
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (G : ℝ) : Prop :=
  0 < G ∧ (∀ t u x, 0 ≤ c t u x) ∧ ∀ t : ℕ,
    ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        c t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) ∧
    Differentiable ℝ
      (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        c t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) ∧
    ∀ z : EuclideanSpace ℝ (Fin m ⊕ Fin n),
      ‖fderiv ℝ
        (fun w : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
          c t (fun j ↦ w.ofLp (Sum.inl j)) (fun i ↦ w.ofLp (Sum.inr i))) z‖ ≤ G

/-- Global Lipschitz bound on instantaneous costs implied by Assumption 3. -/
theorem IsAdversarialConvexCost.abs_sub_le {n m : ℕ}
    {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : ℝ}
    (hc : IsAdversarialConvexCost c G) (t : ℕ)
    (u₁ u₂ : Fin m → ℝ) (x₁ x₂ : Fin n → ℝ) :
    |c t u₁ x₁ - c t u₂ x₂| ≤
      G * (euclideanVecNorm (u₁ - u₂) + euclideanVecNorm (x₁ - x₂)) := by
  obtain ⟨hG, _, ht⟩ := hc
  obtain ⟨_, hdiff, hgrad⟩ := ht t
  let z₁ : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 (Sum.elim u₁ x₁)
  let z₂ : EuclideanSpace ℝ (Fin m ⊕ Fin n) := WithLp.toLp 2 (Sum.elim u₂ x₂)
  have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hdiff z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ ↦ hgrad z) convex_univ (Set.mem_univ z₂) (Set.mem_univ z₁)
  have hnorm : ‖z₁ - z₂‖ ≤ euclideanVecNorm (u₁ - u₂) + euclideanVecNorm (x₁ - x₂) := by
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤
        (euclideanVecNorm (u₁ - u₂) + euclideanVecNorm (x₁ - x₂)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp only [z₁, z₂, WithLp.ofLp_sub, Pi.sub_apply, Sum.elim_inl,
        Sum.elim_inr, Real.norm_eq_abs, sq_abs]
      have hu : ∑ j : Fin m, (u₁ j - u₂ j) ^ 2 = euclideanVecNorm (u₁ - u₂) ^ 2 := by
        rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hx : ∑ i : Fin n, (x₁ i - x₂ i) ^ 2 = euclideanVecNorm (x₁ - x₂) ^ 2 := by
        rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hu, hx]
      nlinarith [euclideanVecNorm_nonneg (u₁ - u₂), euclideanVecNorm_nonneg (x₁ - x₂)]
    nlinarith [norm_nonneg (z₁ - z₂), euclideanVecNorm_nonneg (u₁ - u₂),
      euclideanVecNorm_nonneg (x₁ - x₂)]
  calc |c t u₁ x₁ - c t u₂ x₂|
      = ‖c t (fun j ↦ z₁.ofLp (Sum.inl j)) (fun i ↦ z₁.ofLp (Sum.inr i)) -
          c t (fun j ↦ z₂.ofLp (Sum.inl j)) (fun i ↦ z₂.ofLp (Sum.inr i))‖ := by
        simp [z₁, z₂, Real.norm_eq_abs]
    _ ≤ G * ‖z₁ - z₂‖ := hlip
    _ ≤ G * (euclideanVecNorm (u₁ - u₂) + euclideanVecNorm (x₁ - x₂)) :=
        mul_le_mul_of_nonneg_left hnorm hG.le

/-- Cumulative cost $\sum_{t=0}^{T-1} c_t(u_t, x_t)$ over horizon $T$. -/
def totalCost {n m : ℕ} (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, c t (u t) (x t)

/-- Definitional formula for `totalCost`. -/
theorem totalCost_def {n m : ℕ} (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (T : ℕ) :
    totalCost c u x T = ∑ t ∈ Finset.range T, c t (u t) (x t) := rfl

/-- Definition 2: policy regret $\mathrm{rgt}_T(\mathcal{A}, \Pi)$ comparing `(u, x)` over $T$
steps against the infimal cumulative cost over a reference trajectory class $\Pi$. -/
noncomputable def policyRegret {n m : ℕ} (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ)
    (policyClass : Set ((ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ))) (T : ℕ) : ℝ :=
  totalCost c u x T - sInf { J : ℝ | ∃ traj ∈ policyClass, J = totalCost c traj.1 traj.2 T }

end SystemAndAssumptions

/-! ### 2. DAC, Accumulated Disturbance, ADAC, and Horizon Regimes -/

section ControllersAndDisturbances

/-- Zero-extended past vector lookup returning $v(t - k)$ for $k \le t$ and $0$ for $t < k$. -/
def histVec {d : ℕ} (v : ℕ → Fin d → ℝ) (t k : ℕ) : Fin d → ℝ :=
  if k ≤ t then v (t - k) else 0

@[simp]
lemma histVec_of_le {d : ℕ} (v : ℕ → Fin d → ℝ) {t k : ℕ} (hk : k ≤ t) :
    histVec v t k = v (t - k) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

@[simp]
lemma histVec_of_lt {d : ℕ} (v : ℕ → Fin d → ℝ) {t k : ℕ} (ht : t < k) :
    histVec v t k = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr ht)

@[simp]
lemma histVec_succ {d : ℕ} (v : ℕ → Fin d → ℝ) (t k : ℕ) :
    histVec v (t + 1) (k + 1) = histVec v t k := by
  simp [histVec]

/-- Discrete-time noisy LTI trajectory starting at $x_0 \in \mathbb{R}^n$ with
$x(t + 1) = A x(t) + B u(t) + w(t)$. -/
def noisyTrajectory {n m : ℕ} (lti : LTIMatrices n m) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => lti.A *ᵥ noisyTrajectory lti x₀ u w t + lti.B *ᵥ u t + w t

@[simp, grind =]
lemma noisyTrajectory_zero {n m : ℕ} (lti : LTIMatrices n m) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) :
    noisyTrajectory lti x₀ u w 0 = x₀ := rfl

@[simp, grind =]
lemma noisyTrajectory_succ {n m : ℕ} (lti : LTIMatrices n m) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    noisyTrajectory lti x₀ u w (t + 1) =
      lti.A *ᵥ noisyTrajectory lti x₀ u w t + lti.B *ᵥ u t + w t := rfl

/-- Definition 3: Disturbance-Action Controller (DAC)
$u_t^{(\mathrm{DAC})} = K x_t + \sum_{i=1}^L M^{(i)} w_{t-i}$ with $w_s = 0$ for $s < 0$. -/
def dacControl {n m L : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (t : ℕ) : Fin m → ℝ :=
  K *ᵥ x t + ∑ i : Fin L, M i *ᵥ histVec w t (i.1 + 1)

/-- Definition 4: accumulated disturbance $\mathbf{w}_t = \sum_{i=0}^t A^i w_{t-i}$. -/
def accDisturbance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) : Fin n → ℝ :=
  ∑ i ∈ Finset.range (t + 1), (A ^ i) *ᵥ w (t - i)

/-- Definitional formula for `accDisturbance`. -/
theorem accDisturbance_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) :
    accDisturbance A w t = ∑ i ∈ Finset.range (t + 1), (A ^ i) *ᵥ w (t - i) := rfl

@[simp, grind =]
lemma accDisturbance_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) :
    accDisturbance A w 0 = w 0 := by
  simp [accDisturbance]

/-- Recursive one-step update $\mathbf{w}_{t+1} = A \mathbf{w}_t + w_{t+1}$. -/
@[simp, grind =]
theorem accDisturbance_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) :
    accDisturbance A w (t + 1) = A *ᵥ accDisturbance A w t + w (t + 1) := by
  rw [accDisturbance_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, Matrix.one_mulVec, Nat.succ_sub_succ_eq_sub]
  congr 1
  rw [accDisturbance_def, ← mulVecLin_apply, map_sum A.mulVecLin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ', mulVecLin_apply, mulVec_mulVec]

/-- Uniform $\ell^2$-norm bound $\|\mathbf{w}_t\|_2 \le \frac{\varepsilon}{1 - \rho}$ for
$(1, \rho)$-exponentially stable $A$ and $\varepsilon$-bounded disturbances $w_t$. -/
theorem euclideanVecNorm_accDisturbance_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε : ℝ}
    (hA : ExpStable A 1 ρ) (hw : IsBoundedDisturbance w ε) (t : ℕ) :
    euclideanVecNorm (accDisturbance A w t) ≤ ε / (1 - ρ) := by
  have hρ_pos : 0 < ρ := hA.rho_pos
  have hρ_lt : ρ < 1 := hA.rho_lt_one
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hterm : ∀ i ∈ Finset.range (t + 1),
      euclideanVecNorm ((A ^ i) *ᵥ w (t - i)) ≤ ε * ρ ^ i := by
    intro i _
    calc euclideanVecNorm ((A ^ i) *ᵥ w (t - i))
        ≤ ‖A ^ i‖ * euclideanVecNorm (w (t - i)) := euclideanVecNorm_mulVec_le _ _
      _ ≤ ρ ^ i * ε := mul_le_mul (hA.norm_pow_le_one i) (hw.2 (t - i))
          (euclideanVecNorm_nonneg _) (pow_nonneg (le_of_lt hρ_pos) i)
      _ = ε * ρ ^ i := mul_comm _ _
  have hgeom : ∑ i ∈ Finset.range (t + 1), ρ ^ i ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq (ne_of_lt hρ_lt)]
    have h1 : 0 ≤ ρ ^ (t + 1) := pow_nonneg (le_of_lt hρ_pos) (t + 1)
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1ρ)
  calc euclideanVecNorm (accDisturbance A w t)
      ≤ ∑ i ∈ Finset.range (t + 1), euclideanVecNorm ((A ^ i) *ᵥ w (t - i)) :=
        euclideanVecNorm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (t + 1), ε * ρ ^ i := Finset.sum_le_sum hterm
    _ = ε * ∑ i ∈ Finset.range (t + 1), ρ ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom hw.1
    _ = ε / (1 - ρ) := mul_one_div ε (1 - ρ)

/-- Decomposition of a zero-initialized noisy trajectory into clean trajectory plus accumulated
disturbance: $x_{t+1} = x_{t+1}^c + \mathbf{w}_t$. -/
theorem noisyState_eq_cleanState_add_accDisturbance {n m : ℕ} (lti : LTIMatrices n m)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    noisyTrajectory lti 0 u w (t + 1) =
      controlTrajectory lti.A lti.B 0 u (t + 1) + accDisturbance lti.A w t := by
  induction t with
  | zero => simp [noisyTrajectory, controlTrajectory_succ, controlTrajectory_zero, accDisturbance]
  | succ t ih =>
    rw [noisyTrajectory_succ, ih, accDisturbance_succ, mulVec_add]
    conv_rhs => rw [controlTrajectory_succ]
    abel

/-- Definition 5: Accumulated Disturbance-Action Controller (ADAC)
$u_t^{(\mathrm{ADAC})} = K x_t + \sum_{i=1}^L M^{(i)} \mathbf{w}_{t-i}$ with
$\mathbf{w}_s = 0$ for $s < 0$. -/
def adacControl {n m L : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (accW : ℕ → Fin n → ℝ) (x : ℕ → Fin n → ℝ)
    (t : ℕ) : Fin m → ℝ :=
  K *ᵥ x t + ∑ i : Fin L, M i *ᵥ histVec accW t (i.1 + 1)

/-- Open-loop ADAC policy control sequence ($K = 0$):
$u_t(\mathbf{M} \mid \{\mathbf{w}_t\}) = \sum_{i=1}^L M^{(i)} \mathbf{w}_{t-i}$. -/
def adacPolicyControl {n m L : ℕ} (M : Fin L → Matrix (Fin m) (Fin n) ℝ)
    (accW : ℕ → Fin n → ℝ) (t : ℕ) : Fin m → ℝ :=
  ∑ i : Fin L, M i *ᵥ histVec accW t (i.1 + 1)

/-- Definitional formula for `adacPolicyControl`. -/
theorem adacPolicyControl_def {n m L : ℕ} (M : Fin L → Matrix (Fin m) (Fin n) ℝ)
    (accW : ℕ → Fin n → ℝ) (t : ℕ) :
    adacPolicyControl M accW t = ∑ i : Fin L, M i *ᵥ histVec accW t (i.1 + 1) := rfl

@[simp]
lemma adacControl_zero_gain {n m L : ℕ} (M : Fin L → Matrix (Fin m) (Fin n) ℝ)
    (accW : ℕ → Fin n → ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ) :
    adacControl (0 : Matrix (Fin m) (Fin n) ℝ) M accW x t = adacPolicyControl M accW t := by
  simp [adacControl, adacPolicyControl]

/-- Zero-initialized state trajectory $x_t(\mathbf{M} \mid \{\mathbf{w}_t\})$ driven by
`adacPolicyControl M accW` and disturbance `w`. -/
def adacPolicyState {n m L : ℕ} (lti : LTIMatrices n m) (w : ℕ → Fin n → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (accW : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ :=
  noisyTrajectory lti 0 (adacPolicyControl M accW) w

/-- Definitional formula for `adacPolicyState`. -/
theorem adacPolicyState_def {n m L : ℕ} (lti : LTIMatrices n m) (w : ℕ → Fin n → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (accW : ℕ → Fin n → ℝ) :
    adacPolicyState lti w M accW = noisyTrajectory lti 0 (adacPolicyControl M accW) w := rfl

@[simp, grind =]
lemma adacPolicyState_zero {n m L : ℕ} (lti : LTIMatrices n m) (w : ℕ → Fin n → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (accW : ℕ → Fin n → ℝ) :
    adacPolicyState lti w M accW 0 = 0 := rfl

@[simp, grind =]
lemma adacPolicyState_succ {n m L : ℕ} (lti : LTIMatrices n m) (w : ℕ → Fin n → ℝ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (accW : ℕ → Fin n → ℝ) (t : ℕ) :
    adacPolicyState lti w M accW (t + 1) =
      lti.A *ᵥ adacPolicyState lti w M accW t + lti.B *ᵥ adacPolicyControl M accW t + w t := rfl

/-- Reference ADAC trajectory class $\Pi^{\mathrm{ADAC}}$ induced by parameter set $\mathbb{M}$
and true accumulated disturbances $\mathbf{w}_t$. -/
def adacTrajectorySet {n m L : ℕ} (lti : LTIMatrices n m) (w : ℕ → Fin n → ℝ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)) :
    Set ((ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ)) :=
  { traj | ∃ M ∈ Mset,
      traj = (adacPolicyControl M (accDisturbance lti.A w),
              adacPolicyState lti w M (accDisturbance lti.A w)) }

/-- Definitional characterization of membership in `adacTrajectorySet`. -/
theorem adacTrajectorySet_def {n m L : ℕ} (lti : LTIMatrices n m) (w : ℕ → Fin n → ℝ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)) :
    adacTrajectorySet lti w Mset =
      { traj | ∃ M ∈ Mset,
          traj = (adacPolicyControl M (accDisturbance lti.A w),
                  adacPolicyState lti w M (accDisturbance lti.A w)) } := rfl

/-- Assumption 4: $\mathbb{M} \subseteq (\mathbb{R}^{m \times n})^L$ is nonempty, closed, convex,
and uniformly operator-norm bounded by $D > 0$. -/
def IsConvexControllerSet {n m : ℕ} (L : ℕ)
    (Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)) (D : ℝ) : Prop :=
  Mset.Nonempty ∧ IsClosed Mset ∧ Convex ℝ Mset ∧ 0 < D ∧
    ∀ M ∈ Mset, ∀ i : Fin L, ‖M i‖ ≤ D

/-- Assumptions 5 and 6: horizon regime $2n \le L$, $\log T \le L$,
$(m + n + 1)L \le N$, and $N < T^{2/3}$. -/
def IsHorizonRegime (m n L N T : ℕ) : Prop :=
  2 * n ≤ L ∧ Real.log (T : ℝ) ≤ (L : ℝ) ∧
    (m + n + 1) * L ≤ N ∧ (N : ℝ) < (T : ℝ) ^ ((2 : ℝ) / 3)

lemma IsHorizonRegime.one_le_L {m n L N T : ℕ}
    (hreg : IsHorizonRegime m n L N T) (hT : 2 ≤ T) :
    1 ≤ L := by
  have hlog : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hlog hreg.2.1
  have hLnat : 0 < L := by exact_mod_cast hLpos
  omega

lemma IsHorizonRegime.L_add_two_mul_le_N {m n L N T : ℕ}
    (hreg : IsHorizonRegime m n L N T) (hL : 1 ≤ L) :
    L + 2 * n ≤ N := by
  obtain ⟨h2n, _, hN, _⟩ := hreg
  have h1 : (n + 1) * L ≤ (m + n + 1) * L :=
    Nat.mul_le_mul_right L (show n + 1 ≤ m + n + 1 by omega)
  have h2 : 2 * n ≤ n * L := by
    calc 2 * n = n * 2 := Nat.mul_comm 2 n
      _ ≤ n * L := by
        cases n with
        | zero => simp
        | succ k => exact Nat.mul_le_mul_left (k + 1) (by omega)
  have h3 : (n + 1) * L = n * L + L := by rw [Nat.add_mul, Nat.one_mul]
  omega

lemma IsHorizonRegime.N_lt_T {m n L N T : ℕ}
    (hreg : IsHorizonRegime m n L N T) (hT : 1 ≤ T) :
    N < T := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hpow : (T : ℝ) ^ ((2 : ℝ) / 3) ≤ (T : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  rw [Real.rpow_one] at hpow
  have hlt : (N : ℝ) < (T : ℝ) := lt_of_lt_of_le hreg.2.2.2 hpow
  exact_mod_cast hlt

end ControllersAndDisturbances

/-! ### 3. Hankel Predictor, Algorithms 1–4, and Trajectory Equivalence -/

section HankelAlgorithmsAndLemma1

/-- Stacked Hankel matrix $H_{ux} = \begin{bmatrix} H_L(u) \\ H_L(x)[1,:] \end{bmatrix}$. -/
def hankelStackedUI {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin L × Fin m ⊕ Fin n) (Fin (N - L + 1)) ℝ :=
  Matrix.fromRows (Matrix.seqBlockHankel L N u) (Matrix.blockHankelRow L N x ⟨0, hL⟩)

/-- Definitional formula for `hankelStackedUI`. -/
theorem hankelStackedUI_def {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    hankelStackedUI L N hL u x =
      Matrix.fromRows (Matrix.seqBlockHankel L N u) (Matrix.blockHankelRow L N x ⟨0, hL⟩) := rfl

@[simp]
lemma hankelStackedUI_apply_inl {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (p : Fin L × Fin m) (j : Fin (N - L + 1)) :
    hankelStackedUI L N hL u x (Sum.inl p) j = u (j.1 + p.1.1) p.2 := rfl

@[simp]
lemma hankelStackedUI_apply_inr {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (i : Fin n) (j : Fin (N - L + 1)) :
    hankelStackedUI L N hL u x (Sum.inr i) j = x j.1 i := by
  simp [hankelStackedUI]

/-- Minimum-norm Hankel linear predictor
$H = H_L(x)[L,:] H_{ux}^\top (H_{ux} H_{ux}^\top)^{-1}$. -/
noncomputable def hankelPredictor {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    Matrix (Fin n) (Fin L × Fin m ⊕ Fin n) ℝ :=
  Matrix.blockHankelRow L N x ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ *
    (hankelStackedUI L N hL u x)ᵀ *
    ((hankelStackedUI L N hL u x) * (hankelStackedUI L N hL u x)ᵀ)⁻¹

/-- Definitional formula for `hankelPredictor`. -/
theorem hankelPredictor_def {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    hankelPredictor L N hL u x =
      Matrix.blockHankelRow L N x ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ *
        (hankelStackedUI L N hL u x)ᵀ *
        ((hankelStackedUI L N hL u x) * (hankelStackedUI L N hL u x)ᵀ)⁻¹ := rfl

/-- Stacked predictor right-hand side $\begin{bmatrix} \mathbf{u} \\ x_{\mathrm{init}} -
\mathbf{w}_{\mathrm{init}} \end{bmatrix}$. -/
def stackedPredictorInput {m n L : ℕ} (uWindow : Fin L → Fin m → ℝ)
    (xInit accWInit : Fin n → ℝ) : Fin L × Fin m ⊕ Fin n → ℝ :=
  Sum.elim (Function.uncurry uWindow) (xInit - accWInit)

/-- Definitional formula for `stackedPredictorInput`. -/
theorem stackedPredictorInput_def {m n L : ℕ} (uWindow : Fin L → Fin m → ℝ)
    (xInit accWInit : Fin n → ℝ) :
    stackedPredictorInput uWindow xInit accWInit =
      Sum.elim (Function.uncurry uWindow) (xInit - accWInit) := rfl

/-- Algorithm 1 (`AccNoise`): data-driven accumulated disturbance estimator
$\hat{\mathbf{w}}_t = x_{t+1} - H \begin{bmatrix} \mathbf{u} \\ x_{t-L+2} -
\mathbf{w}_{t-L+1} \end{bmatrix}$. -/
noncomputable def accNoiseAlg {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (uWindow : Fin L → Fin m → ℝ) (xInit xNext accWInit : Fin n → ℝ) : Fin n → ℝ :=
  xNext - hankelPredictor L N hL uData xData *ᵥ stackedPredictorInput uWindow xInit accWInit

/-- Definitional formula for `accNoiseAlg`. -/
theorem accNoiseAlg_def {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (uWindow : Fin L → Fin m → ℝ) (xInit xNext accWInit : Fin n → ℝ) :
    accNoiseAlg L N hL uData xData uWindow xInit xNext accWInit =
      xNext - hankelPredictor L N hL uData xData *ᵥ stackedPredictorInput uWindow xInit accWInit :=
  rfl

/-- Prefix trajectory table $\tilde{x}$ maintained across iterations of Algorithm 2 (`PiTraj`). -/
noncomputable def piTrajPrefix {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) : ℕ → ℕ → Fin n → ℝ
  | 0 => 0
  | τ + 1 =>
    let xPrev := piTrajPrefix L N hL uData xData accW M τ
    let uTilde := adacPolicyControl M accW
    let uWin : Fin L → Fin m → ℝ := fun k ↦ histVec uTilde (τ + 1) (L - 1 - k.1)
    let xInit := histVec xPrev (τ + 1) (L - 1)
    let wInit := histVec accW τ (L - 1)
    Function.update xPrev (τ + 1)
      (hankelPredictor L N hL uData xData *ᵥ stackedPredictorInput uWin xInit wInit + accW τ)

/-- Zero-step equation for `piTrajPrefix`. -/
lemma piTrajPrefix_zero {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) :
    piTrajPrefix L N hL uData xData accW M 0 = 0 := rfl

/-- Step recurrence for `piTrajPrefix`. -/
lemma piTrajPrefix_succ {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (τ : ℕ) :
    piTrajPrefix L N hL uData xData accW M (τ + 1) =
      let xPrev := piTrajPrefix L N hL uData xData accW M τ
      let uTilde := adacPolicyControl M accW
      let uWin : Fin L → Fin m → ℝ := fun k ↦ histVec uTilde (τ + 1) (L - 1 - k.1)
      let xInit := histVec xPrev (τ + 1) (L - 1)
      let wInit := histVec accW τ (L - 1)
      Function.update xPrev (τ + 1)
        (hankelPredictor L N hL uData xData *ᵥ stackedPredictorInput uWin xInit wInit + accW τ) :=
  rfl

/-- Algorithm 2 (`PiTraj`): simulated state $\tilde{x}_t(\mathbf{M} \mid \{\mathbf{w}\})$ at
step $t \in \mathbb{N}$. -/
noncomputable def piTrajAlg {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) : Fin n → ℝ :=
  piTrajPrefix L N hL uData xData accW M t t

/-- Definitional formula for `piTrajAlg`. -/
lemma piTrajAlg_def {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    piTrajAlg L N hL uData xData accW M t = piTrajPrefix L N hL uData xData accW M t t := rfl

/-- Initial state `piTrajAlg ... 0 = 0`. -/
lemma piTrajAlg_zero {m n : ℕ} (L N : ℕ) (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) :
    piTrajAlg L N hL uData xData accW M 0 = 0 := rfl

/-- Control window $(u_{t-L+2}, \dots, u_t, 0)$ fed into `accNoiseAlg` at step $t$. -/
def uStepWindow {m : ℕ} (L : ℕ) (u : ℕ → Fin m → ℝ) (t : ℕ) : Fin L → Fin m → ℝ :=
  fun k ↦ if k.1 + 1 < L then histVec u (t + 1) (L - 1 - k.1) else 0

/-- Definitional formula for `uStepWindow`. -/
theorem uStepWindow_def {m : ℕ} (L : ℕ) (u : ℕ → Fin m → ℝ) (t : ℕ) (k : Fin L) :
    uStepWindow L u t k = if k.1 + 1 < L then histVec u (t + 1) (L - 1 - k.1) else 0 := rfl

/-- Linear equivalence identifying $(\mathbb{R}^{m \times n})^L$ with the Frobenius inner-product
space $\mathbb{R}^{L \times m \times n}$. -/
noncomputable def controllerVecEquiv (L m n : ℕ) :
    (Fin L → Matrix (Fin m) (Fin n) ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin L × Fin m × Fin n) where
  toFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2.1 p.2.2
  invFun v i := Matrix.of fun r c ↦ v.ofLp (i, r, c)
  left_inv M := by ext i r c; rfl
  right_inv v := by ext p; rfl
  map_add' M₁ M₂ := by ext p; rfl
  map_smul' a M := by ext p; rfl

/-- Entry formula for `controllerVecEquiv`. -/
lemma controllerVecEquiv_apply (L m n : ℕ)
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (p : Fin L × Fin m × Fin n) :
    (controllerVecEquiv L m n M).ofLp p = M p.1 p.2.1 p.2.2 := rfl

/-- Inverse entry formula for `(controllerVecEquiv L m n).symm`. -/
lemma controllerVecEquiv_symm_apply (L m n : ℕ)
    (v : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) (i : Fin L) (r : Fin m) (c : Fin n) :
    (controllerVecEquiv L m n).symm v i r c = v.ofLp (i, r, c) := rfl

/-- Nonemptiness, closedness, and convexity of the Frobenius-space image of $\mathbb{M}$. -/
lemma convexControllerImage_props {L m n : ℕ}
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) :
    ((controllerVecEquiv L m n) '' Mset).Nonempty ∧
      IsClosed ((controllerVecEquiv L m n) '' Mset) ∧
      Convex ℝ ((controllerVecEquiv L m n) '' Mset) := by
  obtain ⟨hne, hcl, hconv, _, _⟩ := hM
  refine ⟨hne.image _, ?_, hconv.linear_image (controllerVecEquiv L m n).toLinearMap⟩
  have hcont : Continuous (controllerVecEquiv L m n).symm :=
    LinearMap.continuous_of_finiteDimensional (controllerVecEquiv L m n).symm.toLinearMap
  have himg : (controllerVecEquiv L m n) '' Mset = (controllerVecEquiv L m n).symm ⁻¹' Mset := by
    ext v
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨by rintro ⟨M, hMin, rfl⟩; simpa using hMin, fun hv ↦
      ⟨(controllerVecEquiv L m n).symm v, hv, (controllerVecEquiv L m n).apply_symm_apply v⟩⟩
  rw [himg]
  exact hcl.preimage hcont

/-- One-step history update `(x, u, accW, M)` for Algorithm 3 (`cleanTrajADACPolicy`). -/
noncomputable def cleanTrajADACStep {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) (t : ℕ)
    (hist : (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin n) ℝ)) :
    (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin n) ℝ) :=
  let M_t := hist.2.2.2
  let u_t := adacPolicyControl M_t hist.2.2.1 t
  let u_next := Function.update hist.2.1 t u_t
  let x_tp1 := lti.A *ᵥ hist.1 t + lti.B *ᵥ u_t + w t
  let x_next := Function.update hist.1 (t + 1) x_tp1
  let w_t := accNoiseAlg L N hL uData xData (uStepWindow L u_next t)
    (histVec x_next (t + 1) (L - 1)) x_tp1 (histVec hist.2.2.1 t (L - 1))
  let w_next := Function.update hist.2.2.1 t w_t
  let e := controllerVecEquiv L m n
  let hproj := convexControllerImage_props hM
  let f_t : EuclideanSpace ℝ (Fin L × Fin m × Fin n) → ℝ := fun v ↦
    c t (adacPolicyControl (e.symm v) w_next t)
      (piTrajAlg L N hL uData xData w_next (e.symm v) t)
  let g_t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin m × Fin n))).symm
    (fderiv ℝ f_t (e M_t))
  let stepSize := 2 * (L : ℝ) * D / (G * Real.sqrt T)
  let M_tp1 := e.symm (GameTheory.hilbertProjection (e '' Mset) hproj.1 hproj.2.1.isComplete
    hproj.2.2 (e M_t - stepSize • g_t))
  (x_next, u_next, w_next, M_tp1)

/-- Definitional formula for `cleanTrajADACStep`. -/
theorem cleanTrajADACStep_def {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) (t : ℕ)
    (hist : (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin n) ℝ)) :
    cleanTrajADACStep lti c w T L N hL hM G uData xData t hist =
      let M_t := hist.2.2.2
      let u_t := adacPolicyControl M_t hist.2.2.1 t
      let u_next := Function.update hist.2.1 t u_t
      let x_tp1 := lti.A *ᵥ hist.1 t + lti.B *ᵥ u_t + w t
      let x_next := Function.update hist.1 (t + 1) x_tp1
      let w_t := accNoiseAlg L N hL uData xData (uStepWindow L u_next t)
        (histVec x_next (t + 1) (L - 1)) x_tp1 (histVec hist.2.2.1 t (L - 1))
      let w_next := Function.update hist.2.2.1 t w_t
      let e := controllerVecEquiv L m n
      let hproj := convexControllerImage_props hM
      let f_t : EuclideanSpace ℝ (Fin L × Fin m × Fin n) → ℝ := fun v ↦
        c t (adacPolicyControl (e.symm v) w_next t)
          (piTrajAlg L N hL uData xData w_next (e.symm v) t)
      let g_t := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin m × Fin n))).symm
        (fderiv ℝ f_t (e M_t))
      let stepSize := 2 * (L : ℝ) * D / (G * Real.sqrt T)
      let M_tp1 := e.symm (GameTheory.hilbertProjection (e '' Mset) hproj.1 hproj.2.1.isComplete
        hproj.2.2 (e M_t - stepSize • g_t))
      (x_next, u_next, w_next, M_tp1) := rfl

/-- Prefix history `(x, u, accW, M_t)` after `t` steps of Algorithm 3 (`cleanTrajADACPolicy`). -/
noncomputable def cleanTrajADACHistory {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) :
    ℕ → (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ) × (ℕ → Fin n → ℝ) ×
      (Fin L → Matrix (Fin m) (Fin n) ℝ)
  | 0 => (0, 0, 0, 0)
  | t + 1 => cleanTrajADACStep lti c w T L N hL hM G uData xData t
      (cleanTrajADACHistory lti c w T L N hL hM G uData xData t)

@[simp]
lemma cleanTrajADACHistory_zero {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) :
    cleanTrajADACHistory lti c w T L N hL hM G uData xData 0 = (0, 0, 0, 0) := rfl

@[simp]
lemma cleanTrajADACHistory_succ {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) (t : ℕ) :
    cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1) =
      cleanTrajADACStep lti c w T L N hL hM G uData xData t
        (cleanTrajADACHistory lti c w T L N hL hM G uData xData t) := rfl

/-- Algorithm 3 ($\mathcal{A}_0$): adaptive ADAC control sequence $u_t$ driven by clean trajectory
data $(u^d, x^d)$ and OGD updates with step size $\lambda = \frac{2LD}{G\sqrt{T}}$. -/
noncomputable def cleanTrajADACPolicy {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) (t : ℕ) : Fin m → ℝ :=
  (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.1 t

/-- Definitional formula for `cleanTrajADACPolicy`. -/
theorem cleanTrajADACPolicy_def {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ) (t : ℕ) :
    cleanTrajADACPolicy lti c w T L N hL hM G uData xData t =
      (cleanTrajADACHistory lti c w T L N hL hM G uData xData (t + 1)).2.1 t := rfl

/-- Stacked exploration state matrix $X \in \mathbb{R}^{(N \cdot n) \times I_0}$ whose $k$-th
column stacks $x_1^{(k)}, \dots, x_N^{(k)}$. -/
def stackedTrajStates {n : ℕ} (N I₀ : ℕ) (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) :
    Matrix (Fin N × Fin n) (Fin I₀) ℝ :=
  Matrix.of fun p k ↦ xRollouts k (p.1.1 + 1) p.2

@[simp, grind =]
lemma stackedTrajStates_apply {n : ℕ} (N I₀ : ℕ) (xRollouts : Fin I₀ → ℕ → Fin n → ℝ)
    (p : Fin N × Fin n) (k : Fin I₀) :
    stackedTrajStates N I₀ xRollouts p k = xRollouts k (p.1.1 + 1) p.2 := rfl

/-- Stacked exploration input matrix $U \in \mathbb{R}^{(N \cdot m) \times I_0}$ whose $k$-th
column stacks $u_0^{(k)}, \dots, u_{N-1}^{(k)}$. -/
def stackedTrajInputs {m : ℕ} (N I₀ : ℕ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ) :
    Matrix (Fin N × Fin m) (Fin I₀) ℝ :=
  Matrix.of fun p k ↦ uRollouts k p.1.1 p.2

@[simp, grind =]
lemma stackedTrajInputs_apply {m : ℕ} (N I₀ : ℕ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (p : Fin N × Fin m) (k : Fin I₀) :
    stackedTrajInputs N I₀ uRollouts p k = uRollouts k p.1.1 p.2 := rfl

/-- Stage 1 clean state trajectory estimator
$\hat{x}^d = \frac{1}{I_0} X U^\top u^d$. -/
noncomputable def estimateCleanTrajectory {m n : ℕ} (N I₀ : ℕ)
    (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) : Fin n → ℝ :=
  if ht : t < N then
    fun i ↦
      (((I₀ : ℝ)⁻¹ •
        (stackedTrajStates N I₀ xRollouts * (stackedTrajInputs N I₀ uRollouts)ᵀ)) *ᵥ
          fun p : Fin N × Fin m ↦ uData p.1.1 p.2) (⟨t, ht⟩, i)
  else 0

/-- Definitional formula for `estimateCleanTrajectory`. -/
theorem estimateCleanTrajectory_def {m n : ℕ} (N I₀ : ℕ)
    (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) :
    estimateCleanTrajectory N I₀ xRollouts uRollouts uData t =
      if ht : t < N then
        fun i ↦
          (((I₀ : ℝ)⁻¹ •
            (stackedTrajStates N I₀ xRollouts * (stackedTrajInputs N I₀ uRollouts)ᵀ)) *ᵥ
              fun p : Fin N × Fin m ↦ uData p.1.1 p.2) (⟨t, ht⟩, i)
      else 0 := rfl

/-- Zero-initial-state clean trajectory estimate $\hat{x}^d$ with $\hat{x}_0^d = 0$ and
$\hat{x}_{t+1}^d = \bigl(\frac{1}{I_0} X U^\top u^d\bigr)_t$ for $t < N$. -/
noncomputable def estimatedCleanTrajectory {m n : ℕ} (N I₀ : ℕ)
    (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (uData : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => estimateCleanTrajectory N I₀ xRollouts uRollouts uData t

@[simp, grind =]
lemma estimatedCleanTrajectory_zero {m n : ℕ} (N I₀ : ℕ)
    (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (uData : ℕ → Fin m → ℝ) :
    estimatedCleanTrajectory N I₀ xRollouts uRollouts uData 0 = 0 := rfl

@[simp, grind =]
lemma estimatedCleanTrajectory_succ {m n : ℕ} (N I₀ : ℕ)
    (xRollouts : Fin I₀ → ℕ → Fin n → ℝ) (uRollouts : Fin I₀ → ℕ → Fin m → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) :
    estimatedCleanTrajectory N I₀ xRollouts uRollouts uData (t + 1) =
      estimateCleanTrajectory N I₀ xRollouts uRollouts uData t := rfl

/-- Algorithm 4 ($\mathcal{A}$): Explore-Then-Commit data-driven adaptive ADAC policy playing
$I_0$ length-$N$ exploration rollouts for $t < N I_0$ and deploying `cleanTrajADACPolicy` with
estimated clean trajectory $(u^d, \hat{x}^d)$ for $t \ge N I_0$. -/
noncomputable def etcADACPolicy {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T I₀ L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uRollouts : Fin I₀ → ℕ → Fin m → ℝ) (xRollouts : Fin I₀ → ℕ → Fin n → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  if ht : t < N * I₀ then
    have hk : t / N < I₀ := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using ht)
    uRollouts ⟨t / N, hk⟩ (t % N)
  else
    let xHatData := estimatedCleanTrajectory N I₀ xRollouts uRollouts uData
    let cShift : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun s ↦ c (N * I₀ + s)
    let wShift : ℕ → Fin n → ℝ := fun s ↦ w (N * I₀ + s)
    cleanTrajADACPolicy lti cShift wShift T L N hL hM G uData xHatData (t - N * I₀)

/-- Definitional formula for `etcADACPolicy`. -/
theorem etcADACPolicy_def {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T I₀ L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uRollouts : Fin I₀ → ℕ → Fin m → ℝ) (xRollouts : Fin I₀ → ℕ → Fin n → ℝ)
    (uData : ℕ → Fin m → ℝ) (t : ℕ) :
    etcADACPolicy lti c w T I₀ L N hL hN hM G uRollouts xRollouts uData t =
      if ht : t < N * I₀ then
        have hk : t / N < I₀ := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using ht)
        uRollouts ⟨t / N, hk⟩ (t % N)
      else
        let xHatData := estimatedCleanTrajectory N I₀ xRollouts uRollouts uData
        let cShift : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ := fun s ↦ c (N * I₀ + s)
        let wShift : ℕ → Fin n → ℝ := fun s ↦ w (N * I₀ + s)
        cleanTrajADACPolicy lti cShift wShift T L N hL hM G uData xHatData (t - N * I₀) := rfl

/-- Downward monotonicity of persistence of excitation: persistence of excitation of order $K'$
implies persistence of excitation of order $K \le K'$. -/
theorem isPersistentlyExciting_of_le {R m : Type*} [Semiring R] {K K' N : ℕ}
    {u : ℕ → m → R} (hpe : Matrix.IsSeqPersistentlyExciting K' N u) (hKK' : K ≤ K') :
    Matrix.IsSeqPersistentlyExciting K N u := by
  classical
  intro y
  let y' : Fin K' × m → R := fun p ↦ if h : p.1.1 < K then y (⟨p.1.1, h⟩, p.2) else 0
  obtain ⟨α, hα⟩ := hpe y'
  let α' : Fin (N - K + 1) → R := fun j ↦ if hj : j.1 < N - K' + 1 then α ⟨j.1, hj⟩ else 0
  refine ⟨α', ?_⟩
  ext ⟨k, i⟩
  have hentry := congr_fun hα (⟨k.1, Nat.lt_of_lt_of_le k.2 hKK'⟩, i)
  simp only [y', k.2, dite_true, mulVec, dotProduct, seqBlockHankel_apply] at hentry
  simp only [mulVec, dotProduct, seqBlockHankel_apply, α', mul_dite, mul_zero]
  rw [← hentry, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun j : Fin (N - K + 1) ↦ j.1 < N - K' + 1))]
  · symm
    refine Finset.sum_bij (fun (j : Fin (N - K' + 1)) _ ↦ (⟨j.1, by omega⟩ : Fin (N - K + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin (N - K + 1) → ℕ) h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun j _ ↦ (dite_eq_left_iff.mpr fun h ↦ absurd j.2 h).symm)
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Lemma 1 (necessity direction): given a clean trajectory $(u^d, x^d)$ with $u^d$ persistently
exciting of order $L + 2n$, for any noisy trajectory $(x_{1:L}, u_{1:L-1})$, there exists
$\alpha \in \mathbb{R}^{N - L + 1}$ solving the stacked Hankel equation for $(u_{1:L}, x_1 -
\mathbf{w}_0)$ and recovering $\mathbf{w}_i = x_{i+1} - H_L(x^d)[i,:] \alpha$ for every
$i \in \mathrm{Fin}\,L$. -/
theorem exists_blockHankel_sol_of_trajectory {n m L N : ℕ}
    {lti : LTIMatrices n m} {w : ℕ → Fin n → ℝ} {ρ : ℝ}
    (hab : IsControllableStable lti ρ)
    (hL : 0 < L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : Matrix.IsSeqPersistentlyExciting (L + 2 * n) N uData)
    {u : ℕ → Fin m → ℝ} {x : ℕ → Fin n → ℝ}
    (htraj : ∀ k : Fin (L - 1),
      x (k.1 + 2) = lti.A *ᵥ x (k.1 + 1) + lti.B *ᵥ u (k.1 + 1) + w (k.1 + 1)) :
    ∃ α : Fin (N - L + 1) → ℝ,
      hankelStackedUI L N hL uData xData *ᵥ α =
        stackedPredictorInput (fun i : Fin L ↦ u (i.1 + 1)) (x 1) (accDisturbance lti.A w 0) ∧
      ∀ i : Fin L,
        accDisturbance lti.A w i.1 = x (i.1 + 1) - (Matrix.blockHankelRow L N xData i) *ᵥ α := by
  have hpe1 : Matrix.IsSeqPersistentlyExciting (L + Fintype.card (Fin n)) N uData := by
    rw [Fintype.card_fin]
    exact isPersistentlyExciting_of_le hpe (by omega)
  have hN1 : L + Fintype.card (Fin n) ≤ N := by rw [Fintype.card_fin]; omega
  let uHat : Fin L → Fin m → ℝ := fun i ↦ u (i.1 + 1)
  let xHat : Fin L → Fin n → ℝ := fun i ↦ x (i.1 + 1) - accDisturbance lti.A w i.1
  have hcleanHat : ∀ k : Fin (L - 1),
      xHat (k.succ.cast (Nat.sub_add_cancel hL)) =
        lti.A *ᵥ xHat (k.castSucc.cast (Nat.sub_add_cancel hL)) +
          lti.B *ᵥ uHat (k.castSucc.cast (Nat.sub_add_cancel hL)) := by
    intro k
    dsimp [xHat, uHat]
    rw [show k.1 + 1 + 1 = k.1 + 2 by omega, htraj k, accDisturbance_succ, mulVec_sub]
    abel_nf
  obtain ⟨α, huα, hxα⟩ :=
    (Matrix.isCleanLTITrajectory_iff_exists_blockHankel_mulVec
      hab.1 hclean hL hN1 hpe1 uHat xHat).mp hcleanHat
  have hrow : ∀ i : Fin L,
      (Matrix.blockHankelRow L N xData i) *ᵥ α = x (i.1 + 1) - accDisturbance lti.A w i.1 := by
    intro i
    ext r
    simpa [mulVec, dotProduct, blockHankelRow_apply, seqBlockHankel_apply,
      Function.uncurry_apply_pair, xHat] using congr_fun hxα (i, r)
  refine ⟨α, ?_, fun i ↦ by rw [hrow i]; abel⟩
  ext idx
  rcases idx with p | r
  · simpa [hankelStackedUI, stackedPredictorInput, uHat] using congr_fun huα p
  · simpa [hankelStackedUI, stackedPredictorInput] using congr_fun (hrow ⟨0, hL⟩) r

/-- Lemma 1 (iff characterization): under controllability of $(A, B)$ and persistence of
excitation of order $L + 2n$ for $(u^d, x^d)$, $(x_{1:L}, u_{1:L-1})$ obeys the noisy LTI
dynamics with disturbances $w$ if and only if there exists $\alpha \in \mathbb{R}^{N - L + 1}$
satisfying the stacked Hankel equation and the accumulated disturbance relation. -/
theorem trajectory_iff_blockHankel_and_accDisturbance {n m L N : ℕ}
    {lti : LTIMatrices n m} {w : ℕ → Fin n → ℝ} {ρ : ℝ}
    (hab : IsControllableStable lti ρ)
    (hL : 0 < L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : Matrix.IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) :
    (∀ k : Fin (L - 1),
      x (k.1 + 2) = lti.A *ᵥ x (k.1 + 1) + lti.B *ᵥ u (k.1 + 1) + w (k.1 + 1)) ↔
    ∃ α : Fin (N - L + 1) → ℝ,
      hankelStackedUI L N hL uData xData *ᵥ α =
        stackedPredictorInput (fun i : Fin L ↦ u (i.1 + 1)) (x 1) (accDisturbance lti.A w 0) ∧
      ∀ i : Fin L,
        accDisturbance lti.A w i.1 = x (i.1 + 1) - (Matrix.blockHankelRow L N xData i) *ᵥ α := by
  refine ⟨exists_blockHankel_sol_of_trajectory hab hL hN hclean hpe, ?_⟩
  rintro ⟨α, hstack, hacc⟩
  have hpe1 : Matrix.IsSeqPersistentlyExciting (L + Fintype.card (Fin n)) N uData := by
    rw [Fintype.card_fin]
    exact isPersistentlyExciting_of_le hpe (by omega)
  have hN1 : L + Fintype.card (Fin n) ≤ N := by rw [Fintype.card_fin]; omega
  let uHat : Fin L → Fin m → ℝ := fun i ↦ u (i.1 + 1)
  let xHat : Fin L → Fin n → ℝ := fun i ↦ x (i.1 + 1) - accDisturbance lti.A w i.1
  have huα : Matrix.seqBlockHankel L N uData *ᵥ α = Function.uncurry uHat := by
    ext p
    simpa [hankelStackedUI, stackedPredictorInput, uHat] using congr_fun hstack (Sum.inl p)
  have hxα : Matrix.seqBlockHankel L N xData *ᵥ α = Function.uncurry xHat := by
    ext ⟨i, r⟩
    have hi := congr_fun (hacc i) r
    have hrow : (Matrix.blockHankelRow L N xData i *ᵥ α) r =
        (Matrix.seqBlockHankel L N xData *ᵥ α) (i, r) := by
      simp [mulVec, dotProduct, blockHankelRow_apply, seqBlockHankel_apply]
    rw [← hrow]
    dsimp [Function.uncurry_apply_pair, xHat, Pi.sub_apply] at hi ⊢
    linarith
  have hcleanHat :=
    (Matrix.isCleanLTITrajectory_iff_exists_blockHankel_mulVec
      hab.1 hclean hL hN1 hpe1 uHat xHat).mpr ⟨α, huα, hxα⟩
  intro k
  have hk := hcleanHat k
  dsimp [xHat, uHat] at hk
  rw [show k.1 + 1 + 1 = k.1 + 2 by omega, accDisturbance_succ, mulVec_sub] at hk
  have hsub := sub_eq_iff_eq_add.mp hk
  calc x (k.1 + 2)
      = lti.A *ᵥ x (k.1 + 1) - lti.A *ᵥ accDisturbance lti.A w k.1 + lti.B *ᵥ u (k.1 + 1) +
          (lti.A *ᵥ accDisturbance lti.A w k.1 + w (k.1 + 1)) := hsub
    _ = lti.A *ᵥ x (k.1 + 1) + lti.B *ᵥ u (k.1 + 1) + w (k.1 + 1) := by abel

end HankelAlgorithmsAndLemma1

end Papers.arxiv_2308_08138
