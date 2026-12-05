module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Jakob Nylof, Jing Shuang
   Li, Necmiye Ozay, "A Low Rank Approach to Minimize Sensor-to-Actuator Communication in Finite
   Horizon Output Feedback", arXiv:2311.08998 (v1), https://arxiv.org/abs/2311.08998v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.QParameterization
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Problem Statement, Causal Encoder-Decoder Controllers, and Causal Factorization

This module formalizes the foundational objects and problem formulation of Sections 1–3.1 of
Aspeel, Nylof, Li, and Ozay (*A Low Rank Approach to Minimize Sensor-to-Actuator Communication in
Finite Horizon Output Feedback*, `arXiv:2311.08998v1`):

1. **Discrete-time linear time-varying (LTV) plant (`\eqref{eq:dynamics}`)**:
   `LtvPlant` with state trajectories `LtvPlant.stateTrajectory`, measured outputs
   `LtvPlant.outputTrajectory`, and polyhedral safety `IsSafeTrajectory`
   (`Constraint \ref{constraint:safety}`).
2. **Causal encoder-decoder controller (`\eqref{eq:controller}`, `\eqref{eq:causal_ed}`,
   `Constraint \ref{constraint:causal_encoding}`, `Problem \ref{prob:encoderDecoder}`, Remark 2)**:
   `EncoderDecoder`, message encoding `EncoderDecoder.message`, actuator decoding
   `EncoderDecoder.controlInput`, zero-order hold equivalence `zeroOrderHold_of_decoder_const`,
   encoder/decoder matrices `EncoderDecoder.encoderMatrix` and `EncoderDecoder.decoderMatrix`,
   causality predicate `IsCausalEncoderDecoder`, matrix equivalence
   `EncoderDecoder.stackVec_controlInput`, and minimum message count `minMessageCount`.
3. **Block-lower-triangular controllers and causal factorization (`\eqref{eq:controller:linear}`,
   `\eqref{eq:K:block}`, `Definition 1`, `Example \ref{example:minimizing_messages}`)**:
   `linearControlInput`, unique closed-loop trajectory well-posedness
   `LtvPlant.existsUnique_closedLoop`, causal factorization `IsCausalFactorization`, and the
   explicit $4 \times 4$ rank-$2$ example `example_minimizing_messages`.

## Main declarations

- `Papers.arxiv_2311_08998.LtvPlant`,
  `Papers.arxiv_2311_08998.LtvPlant.stateTrajectory`,
  `Papers.arxiv_2311_08998.LtvPlant.outputTrajectory`,
  `Papers.arxiv_2311_08998.LtvPlant.IsDynamicsTrajectory`,
  `Papers.arxiv_2311_08998.IsSafeTrajectory`.
- `Papers.arxiv_2311_08998.EncoderDecoder`,
  `Papers.arxiv_2311_08998.EncoderDecoder.message`,
  `Papers.arxiv_2311_08998.EncoderDecoder.controlInput`,
  `Papers.arxiv_2311_08998.zeroOrderHold_of_decoder_const`,
  `Papers.arxiv_2311_08998.EncoderDecoder.encoderMatrix`,
  `Papers.arxiv_2311_08998.EncoderDecoder.decoderMatrix`,
  `Papers.arxiv_2311_08998.IsCausalEncoderDecoder`,
  `Papers.arxiv_2311_08998.EncoderDecoder.stackVec_controlInput`,
  `Papers.arxiv_2311_08998.exists_encoderDecoder_of_isCausal`,
  `Papers.arxiv_2311_08998.AdmitsSafeEncoderDecoder`,
  `Papers.arxiv_2311_08998.minMessageCount`.
- `Papers.arxiv_2311_08998.linearControlInput`,
  `Papers.arxiv_2311_08998.LtvPlant.closedLoopState`,
  `Papers.arxiv_2311_08998.LtvPlant.closedLoopOutput`,
  `Papers.arxiv_2311_08998.LtvPlant.closedLoopInput`,
  `Papers.arxiv_2311_08998.LtvPlant.existsUnique_closedLoop`,
  `Papers.arxiv_2311_08998.IsSafeLinearController`,
  `Papers.arxiv_2311_08998.AdmitsSafeLinearController`.
- `Papers.arxiv_2311_08998.IsCausalFactorization`,
  `Papers.arxiv_2311_08998.AdmitsCausalFactorization`,
  `Papers.arxiv_2311_08998.example_minimizing_messages`.

## Source correspondence

Corresponds to `root_arxiv.tex` (`arXiv:2311.08998v1`), Section 1
(Notation), Section 2 (`\eqref{eq:dynamics}`, `Constraint \ref{constraint:safety}`,
`Example \ref{example:minimizing_messages}`, `\eqref{eq:controller}`,
`Problem \ref{prob:encoderDecoder}`, Remark 2), and Section 3–3.1 (`\eqref{eq:causal_ed}`,
`Constraint \ref{constraint:causal_encoding}`, `\eqref{eq:controller:linear}`, `\eqref{eq:K:block}`,
`Definition 1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_08998

open Matrix

/-! ### 1. Discrete-time LTV plant and safety constraint -/

section LtvPlant

/-- Discrete-time linear time-varying plant over finite horizon $t = 0, \dots, T$:
$x_{t+1} = A_t x_t + B_t u_t + w_t$ for $t < T$ and $y_t = C_t x_t + v_t$ for $t \le T$. -/
@[ext]
structure LtvPlant (T n_x n_u n_y : ℕ) where
  /-- State transition matrices $A_t \in \mathbb{R}^{n_x \times n_x}$ for $t = 0, \dots, T - 1$. -/
  A : Fin T → Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Input matrices $B_t \in \mathbb{R}^{n_x \times n_u}$ for $t = 0, \dots, T - 1$. -/
  B : Fin T → Matrix (Fin n_x) (Fin n_u) ℝ
  /-- Output matrices $C_t \in \mathbb{R}^{n_y \times n_x}$ for $t = 0, \dots, T$. -/
  C : Fin (T + 1) → Matrix (Fin n_y) (Fin n_x) ℝ

variable {T n_x n_u n_y : ℕ}

/-- State trajectory $x_0, \dots, x_T$ generated by `sys` from initial state `x₀`,
process noise `w`, and control sequence `u`. -/
def LtvPlant.stateTrajectory (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ)
    (t : Fin (T + 1)) : Fin n_x → ℝ :=
  Nat.rec x₀ (fun k x_k ↦
    if hk : k < T then
      sys.A ⟨k, hk⟩ *ᵥ x_k + sys.B ⟨k, hk⟩ *ᵥ u ⟨k, Nat.lt_succ_of_lt hk⟩ + w ⟨k, hk⟩
    else 0) t.val

/-- Definitional unfolding of `LtvPlant.stateTrajectory`. -/
lemma LtvPlant.stateTrajectory_def (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ) :
    sys.stateTrajectory x₀ w u = fun t ↦
      Nat.rec x₀ (fun k x_k ↦
        if hk : k < T then
          sys.A ⟨k, hk⟩ *ᵥ x_k + sys.B ⟨k, hk⟩ *ᵥ u ⟨k, Nat.lt_succ_of_lt hk⟩ + w ⟨k, hk⟩
        else 0) t.val :=
  rfl

/-- Initial state of `LtvPlant.stateTrajectory`. -/
@[simp, grind =]
lemma LtvPlant.stateTrajectory_zero (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ) :
    sys.stateTrajectory x₀ w u 0 = x₀ :=
  rfl

/-- One-step state update of `LtvPlant.stateTrajectory` (`\eqref{eq:dynamics}`). -/
@[simp, grind =]
lemma LtvPlant.stateTrajectory_succ (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (u : Fin (T + 1) → Fin n_u → ℝ) (t : Fin T) :
    sys.stateTrajectory x₀ w u t.succ =
      sys.A t *ᵥ sys.stateTrajectory x₀ w u t.castSucc + sys.B t *ᵥ u t.castSucc + w t := by
  simp only [LtvPlant.stateTrajectory, Fin.val_succ, t.isLt, ↓reduceDIte, Fin.val_castSucc,
    Fin.eta]
  rfl

/-- Output trajectory $y_t = C_t x_t + v_t$ (`\eqref{eq:dynamics}`). -/
def LtvPlant.outputTrajectory (sys : LtvPlant T n_x n_u n_y)
    (x : Fin (T + 1) → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    (t : Fin (T + 1)) : Fin n_y → ℝ :=
  sys.C t *ᵥ x t + v t

/-- Definitional unfolding of `LtvPlant.outputTrajectory`. -/
lemma LtvPlant.outputTrajectory_def (sys : LtvPlant T n_x n_u n_y)
    (x : Fin (T + 1) → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    sys.outputTrajectory x v = fun t ↦ sys.C t *ᵥ x t + v t :=
  rfl

/-- Evaluation of `LtvPlant.outputTrajectory`. -/
@[simp, grind =]
lemma LtvPlant.outputTrajectory_apply (sys : LtvPlant T n_x n_u n_y)
    (x : Fin (T + 1) → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) (t : Fin (T + 1)) :
    sys.outputTrajectory x v t = sys.C t *ᵥ x t + v t :=
  rfl

/-- Relation asserting that `(x, y, u)` satisfies the open-loop dynamics `\eqref{eq:dynamics}`
for initial state `x₀`, process noise `w`, and measurement noise `v`. -/
def LtvPlant.IsDynamicsTrajectory (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    (x : Fin (T + 1) → Fin n_x → ℝ) (y : Fin (T + 1) → Fin n_y → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ) : Prop :=
  x 0 = x₀ ∧
    (∀ t : Fin T, x t.succ = sys.A t *ᵥ x t.castSucc + sys.B t *ᵥ u t.castSucc + w t) ∧
    ∀ t : Fin (T + 1), y t = sys.C t *ᵥ x t + v t

/-- Definitional unfolding of `LtvPlant.IsDynamicsTrajectory`. -/
lemma LtvPlant.isDynamicsTrajectory_def (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    (x : Fin (T + 1) → Fin n_x → ℝ) (y : Fin (T + 1) → Fin n_y → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ) :
    sys.IsDynamicsTrajectory x₀ w v x y u =
      (x 0 = x₀ ∧
        (∀ t : Fin T, x t.succ = sys.A t *ᵥ x t.castSucc + sys.B t *ᵥ u t.castSucc + w t) ∧
        ∀ t : Fin (T + 1), y t = sys.C t *ᵥ x t + v t) :=
  rfl

/-- Equivalence between `LtvPlant.IsDynamicsTrajectory` and explicit trajectory evaluation. -/
@[simp, grind =]
theorem LtvPlant.isDynamicsTrajectory_iff (sys : LtvPlant T n_x n_u n_y) (x₀ : Fin n_x → ℝ)
    (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    (x : Fin (T + 1) → Fin n_x → ℝ) (y : Fin (T + 1) → Fin n_y → ℝ)
    (u : Fin (T + 1) → Fin n_u → ℝ) :
    sys.IsDynamicsTrajectory x₀ w v x y u ↔
      x = sys.stateTrajectory x₀ w u ∧ y = sys.outputTrajectory x v := by
  constructor
  · rintro ⟨hx0, hstep, hy⟩
    have hx : x = sys.stateTrajectory x₀ w u := by
      refine funext fun t ↦ ?_
      induction t using Fin.induction with
      | zero => rw [hx0, sys.stateTrajectory_zero]
      | succ t ih => rw [hstep t, ih, sys.stateTrajectory_succ]
    exact ⟨hx, funext fun t ↦ hy t⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun t ↦ sys.stateTrajectory_succ x₀ w u t, fun _ ↦ rfl⟩

/-- Finite-horizon safety constraint (`Constraint \ref{constraint:safety}`): for a trajectory map
`(x₀, w, v) ↦ (x, u)`, whenever $x_0 \in \mathcal{X}_0$ and $w_t \in \mathcal{W}_t$,
$v_t \in \mathcal{V}_t$ for $t = 0, \dots, T - 1$, we have $u_t \in \mathcal{U}_t$ for
$t = 0, \dots, T - 1$ and $x_t \in \mathcal{X}_t$ for $t = 1, \dots, T$. -/
def IsSafeTrajectory (X : Fin (T + 1) → Set (Fin n_x → ℝ))
    (W : Fin T → Set (Fin n_x → ℝ)) (V : Fin T → Set (Fin n_y → ℝ))
    (U : Fin T → Set (Fin n_u → ℝ))
    (traj : (Fin n_x → ℝ) → (Fin T → Fin n_x → ℝ) → (Fin (T + 1) → Fin n_y → ℝ) →
      (Fin (T + 1) → Fin n_x → ℝ) × (Fin (T + 1) → Fin n_u → ℝ)) : Prop :=
  ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ),
    x₀ ∈ X 0 → (∀ t : Fin T, w t ∈ W t) → (∀ t : Fin T, v t.castSucc ∈ V t) →
    ∀ t : Fin T, (traj x₀ w v).2 t.castSucc ∈ U t ∧ (traj x₀ w v).1 t.succ ∈ X t.succ

/-- Definitional unfolding of `IsSafeTrajectory`. -/
lemma isSafeTrajectory_def (X : Fin (T + 1) → Set (Fin n_x → ℝ))
    (W : Fin T → Set (Fin n_x → ℝ)) (V : Fin T → Set (Fin n_y → ℝ))
    (U : Fin T → Set (Fin n_u → ℝ))
    (traj : (Fin n_x → ℝ) → (Fin T → Fin n_x → ℝ) → (Fin (T + 1) → Fin n_y → ℝ) →
      (Fin (T + 1) → Fin n_x → ℝ) × (Fin (T + 1) → Fin n_u → ℝ)) :
    IsSafeTrajectory X W V U traj =
      ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ),
        x₀ ∈ X 0 → (∀ t : Fin T, w t ∈ W t) → (∀ t : Fin T, v t.castSucc ∈ V t) →
        ∀ t : Fin T, (traj x₀ w v).2 t.castSucc ∈ U t ∧ (traj x₀ w v).1 t.succ ∈ X t.succ :=
  rfl

/-- Characterization of `IsSafeTrajectory`. -/
@[simp, grind =]
lemma isSafeTrajectory_iff (X : Fin (T + 1) → Set (Fin n_x → ℝ))
    (W : Fin T → Set (Fin n_x → ℝ)) (V : Fin T → Set (Fin n_y → ℝ))
    (U : Fin T → Set (Fin n_u → ℝ))
    (traj : (Fin n_x → ℝ) → (Fin T → Fin n_x → ℝ) → (Fin (T + 1) → Fin n_y → ℝ) →
      (Fin (T + 1) → Fin n_x → ℝ) × (Fin (T + 1) → Fin n_u → ℝ)) :
    IsSafeTrajectory X W V U traj ↔
      ∀ (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ),
        x₀ ∈ X 0 → (∀ t : Fin T, w t ∈ W t) → (∀ t : Fin T, v t.castSucc ∈ V t) →
        ∀ t : Fin T, (traj x₀ w v).2 t.castSucc ∈ U t ∧ (traj x₀ w v).1 t.succ ∈ X t.succ :=
  Iff.rfl

end LtvPlant

/-! ### 2. Causal encoder-decoder controller and matrix formulation -/

section EncoderDecoder

variable {T n_u n_y r : ℕ}

/-- Linear encoder-decoder controller sending $r$ scalar messages over horizon $0, \dots, T$
(`\eqref{eq:controller}`): message $k$ is transmitted at time $t_k$ with encoder weights
$e_{(k, \tau)} \in \mathbb{R}^{n_y}$ ($\tau \le t_k$) and actuator decoder weights
$d_{(t, k)} \in \mathbb{R}^{n_u}$ ($t_k \le t$). -/
@[ext]
structure EncoderDecoder (T n_u n_y r : ℕ) where
  /-- Transmission times $t_1 \le \dots \le t_r \in \{0, \dots, T\}$. -/
  t : Fin r → Fin (T + 1)
  /-- Encoder weights $e_{(k, \tau)} \in \mathbb{R}^{n_y}$. -/
  e : Fin r → Fin (T + 1) → Fin n_y → ℝ
  /-- Decoder weights $d_{(t, k)} \in \mathbb{R}^{n_u}$. -/
  d : Fin (T + 1) → Fin r → Fin n_u → ℝ

/-- Scalar message $m_k = \sum_{\tau \le t_k} e_{(k, \tau)}^\top y_\tau$ (`\eqref{eq:controller}`).
-/
def EncoderDecoder.message (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) (k : Fin r) : ℝ :=
  ∑ τ : Fin (T + 1), if τ ≤ ed.t k then ed.e k τ ⬝ᵥ y τ else 0

/-- Definitional unfolding of `EncoderDecoder.message`. -/
lemma EncoderDecoder.message_def (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    ed.message y = fun k ↦ ∑ τ : Fin (T + 1), if τ ≤ ed.t k then ed.e k τ ⬝ᵥ y τ else 0 :=
  rfl

/-- Evaluation of `EncoderDecoder.message`. -/
@[simp, grind =]
lemma EncoderDecoder.message_apply (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) (k : Fin r) :
    ed.message y k = ∑ τ : Fin (T + 1), if τ ≤ ed.t k then ed.e k τ ⬝ᵥ y τ else 0 :=
  rfl

/-- Control input $u_t = \sum_{k : t_k \le t} d_{(t, k)} m_k$ (`\eqref{eq:controller}`). -/
def EncoderDecoder.controlInput (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) (t' : Fin (T + 1)) : Fin n_u → ℝ :=
  ∑ k : Fin r, if ed.t k ≤ t' then ed.message y k • ed.d t' k else 0

/-- Definitional unfolding of `EncoderDecoder.controlInput`. -/
lemma EncoderDecoder.controlInput_def (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    ed.controlInput y =
      fun t' ↦ ∑ k : Fin r, if ed.t k ≤ t' then ed.message y k • ed.d t' k else 0 :=
  rfl

/-- Evaluation of `EncoderDecoder.controlInput`. -/
@[simp, grind =]
lemma EncoderDecoder.controlInput_apply (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) (t' : Fin (T + 1)) :
    ed.controlInput y t' =
      ∑ k : Fin r, if ed.t k ≤ t' then ed.message y k • ed.d t' k else 0 :=
  rfl

/-- Encoder matrix $\mathbf{E} \in \mathbb{R}^{r \times (T + 1) n_y}$ with entries
$\mathbf{E}_{k, (\tau, j)} = (e_{(k, \tau)})_j$ for $\tau \le t_k$ and $0$ for $\tau > t_k$
(`\eqref{eq:causal_ed}`). -/
def EncoderDecoder.encoderMatrix (ed : EncoderDecoder T n_u n_y r) :
    Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ :=
  Matrix.of fun k q ↦ if q.1 ≤ ed.t k then ed.e k q.1 q.2 else 0

/-- Definitional unfolding of `EncoderDecoder.encoderMatrix`. -/
lemma EncoderDecoder.encoderMatrix_def (ed : EncoderDecoder T n_u n_y r) :
    ed.encoderMatrix = Matrix.of fun k q ↦ if q.1 ≤ ed.t k then ed.e k q.1 q.2 else 0 :=
  rfl

/-- Entry evaluation of `EncoderDecoder.encoderMatrix`. -/
@[simp, grind =]
lemma EncoderDecoder.encoderMatrix_apply (ed : EncoderDecoder T n_u n_y r)
    (k : Fin r) (q : Fin (T + 1) × Fin n_y) :
    ed.encoderMatrix k q = if q.1 ≤ ed.t k then ed.e k q.1 q.2 else 0 :=
  rfl

/-- Decoder matrix $\mathbf{D} \in \mathbb{R}^{(T + 1) n_u \times r}$ with entries
$\mathbf{D}_{(t, i), k} = (d_{(t, k)})_i$ for $t_k \le t$ and $0$ for $t < t_k$
(`\eqref{eq:causal_ed}`). -/
def EncoderDecoder.decoderMatrix (ed : EncoderDecoder T n_u n_y r) :
    Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ :=
  Matrix.of fun p k ↦ if ed.t k ≤ p.1 then ed.d p.1 k p.2 else 0

/-- Definitional unfolding of `EncoderDecoder.decoderMatrix`. -/
lemma EncoderDecoder.decoderMatrix_def (ed : EncoderDecoder T n_u n_y r) :
    ed.decoderMatrix = Matrix.of fun p k ↦ if ed.t k ≤ p.1 then ed.d p.1 k p.2 else 0 :=
  rfl

/-- Entry evaluation of `EncoderDecoder.decoderMatrix`. -/
@[simp, grind =]
lemma EncoderDecoder.decoderMatrix_apply (ed : EncoderDecoder T n_u n_y r)
    (p : Fin (T + 1) × Fin n_u) (k : Fin r) :
    ed.decoderMatrix p k = if ed.t k ≤ p.1 then ed.d p.1 k p.2 else 0 :=
  rfl

/-- Causality condition for encoder/decoder matrix pairs
(`Constraint \ref{constraint:causal_encoding}`):
with respect to transmission schedule $t : \mathrm{Fin}\,r \to \mathrm{Fin}\,(T + 1)$,
$\mathbf{E}_{k, \tau n_y + j} = 0$ for $\tau > t_k$ and $\mathbf{D}_{t n_u + i, k} = 0$ for
$t < t_k$. -/
def IsCausalEncoderDecoder (t : Fin r → Fin (T + 1))
    (D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ) : Prop :=
  (∀ (k : Fin r) (τ : Fin (T + 1)) (j : Fin n_y), t k < τ → E k (τ, j) = 0) ∧
    (∀ (k : Fin r) (t' : Fin (T + 1)) (i : Fin n_u), t' < t k → D (t', i) k = 0)

/-- Definitional unfolding of `IsCausalEncoderDecoder`. -/
lemma isCausalEncoderDecoder_def (t : Fin r → Fin (T + 1))
    (D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ) :
    IsCausalEncoderDecoder t D E =
      ((∀ (k : Fin r) (τ : Fin (T + 1)) (j : Fin n_y), t k < τ → E k (τ, j) = 0) ∧
        (∀ (k : Fin r) (t' : Fin (T + 1)) (i : Fin n_u), t' < t k → D (t', i) k = 0)) :=
  rfl

/-- Characterization of `IsCausalEncoderDecoder`. -/
@[simp, grind =]
lemma isCausalEncoderDecoder_iff {t : Fin r → Fin (T + 1)}
    {D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ}
    {E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ} :
    IsCausalEncoderDecoder t D E ↔
      (∀ (k : Fin r) (τ : Fin (T + 1)) (j : Fin n_y), t k < τ → E k (τ, j) = 0) ∧
        (∀ (k : Fin r) (t' : Fin (T + 1)) (i : Fin n_u), t' < t k → D (t', i) k = 0) :=
  Iff.rfl

/-- The matrices `(ed.decoderMatrix, ed.encoderMatrix)` associated with any `EncoderDecoder`
satisfy `IsCausalEncoderDecoder ed.t`. -/
theorem EncoderDecoder.isCausalEncoderDecoder (ed : EncoderDecoder T n_u n_y r) :
    IsCausalEncoderDecoder ed.t ed.decoderMatrix ed.encoderMatrix := by
  refine ⟨fun k τ j hlt ↦ ?_, fun k t' i hlt ↦ ?_⟩
  · simp [not_le.mpr hlt]
  · simp [not_le.mpr hlt]

/-- Message vector identity $\mathbf{m} = \mathbf{E} \mathbf{y}$. -/
theorem EncoderDecoder.message_eq_mulVec (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    ed.message y = ed.encoderMatrix *ᵥ stackVec y := by
  ext k
  simp only [message_apply, mulVec, dotProduct, encoderMatrix_apply, stackVec_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ ≤ ed.t k <;> simp [hτ]

/-- Compact controller representation $\mathbf{u} = \mathbf{D} \mathbf{E} \mathbf{y}$ (`Section 3`).
-/
theorem EncoderDecoder.stackVec_controlInput (ed : EncoderDecoder T n_u n_y r)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    stackVec (ed.controlInput y) = (ed.decoderMatrix * ed.encoderMatrix) *ᵥ stackVec y := by
  rw [← mulVec_mulVec, ← ed.message_eq_mulVec]
  ext ⟨t', i⟩
  simp only [stackVec_apply, controlInput_apply, Finset.sum_apply, mulVec, dotProduct,
    decoderMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : ed.t k ≤ t' <;> simp [hk, mul_comm]

/-- For any causal pair `(D, E)` relative to `t`, the product `D * E` is
`(n_u, n_y)`-block-lower-triangular. -/
theorem isBlockLowerTriangular_mul_of_isCausal {t : Fin r → Fin (T + 1)}
    {D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ}
    {E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ}
    (hcausal : IsCausalEncoderDecoder t D E) :
    (D * E).IsBlockLowerTriangular := by
  intro t' τ i j hlt
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases htk : t' < t k
  · rw [hcausal.2 k t' i htk, zero_mul]
  · have hkτ : t k < τ := lt_of_le_of_lt (not_lt.mp htk) hlt
    rw [hcausal.1 k τ j hkτ, mul_zero]

/-- For any `EncoderDecoder`, `ed.decoderMatrix * ed.encoderMatrix` is
`(n_u, n_y)`-block-lower-triangular. -/
theorem EncoderDecoder.isBlockLowerTriangular_mul (ed : EncoderDecoder T n_u n_y r) :
    (ed.decoderMatrix * ed.encoderMatrix).IsBlockLowerTriangular :=
  isBlockLowerTriangular_mul_of_isCausal ed.isCausalEncoderDecoder

/-- Converse realization (`Section 3`): any `(D, E)` satisfying `IsCausalEncoderDecoder t D E`
defines an `EncoderDecoder` whose encoder/decoder matrices recover `(D, E)`. -/
theorem exists_encoderDecoder_of_isCausal (t : Fin r → Fin (T + 1))
    (D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ)
    (hcausal : IsCausalEncoderDecoder t D E) :
    ∃ ed : EncoderDecoder T n_u n_y r,
      ed.t = t ∧ ed.decoderMatrix = D ∧ ed.encoderMatrix = E ∧
        ∀ y : Fin (T + 1) → Fin n_y → ℝ, stackVec (ed.controlInput y) = (D * E) *ᵥ stackVec y := by
  let ed : EncoderDecoder T n_u n_y r := ⟨t, fun k τ j ↦ E k (τ, j), fun t' k i ↦ D (t', i) k⟩
  have hD : ed.decoderMatrix = D := by
    ext ⟨t', i⟩ k
    simp only [EncoderDecoder.decoderMatrix_apply, ed]
    split_ifs with h
    · rfl
    · exact (hcausal.2 k t' i (lt_of_not_ge h)).symm
  have hE : ed.encoderMatrix = E := by
    ext k ⟨τ, j⟩
    simp only [EncoderDecoder.encoderMatrix_apply, ed]
    split_ifs with h
    · rfl
    · exact (hcausal.1 k τ j (lt_of_not_ge h)).symm
  refine ⟨ed, rfl, hD, hE, fun y ↦ ?_⟩
  rw [ed.stackVec_controlInput, hD, hE]

end EncoderDecoder

/-! ### 3. Linear output-feedback controllers, closed-loop trajectories, and causal factorization
-/

section LinearFeedback

variable {T n_x n_u n_y r : ℕ}

/-- Linear output-feedback controller action $u_t = (\mathbf{K} \mathbf{y})_t$
(`\eqref{eq:controller:linear}`). -/
def linearControlInput (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (y : Fin (T + 1) → Fin n_y → ℝ) (t : Fin (T + 1)) (i : Fin n_u) : ℝ :=
  (K *ᵥ stackVec y) (t, i)

/-- Definitional unfolding of `linearControlInput`. -/
lemma linearControlInput_def (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    linearControlInput K y = fun t i ↦ (K *ᵥ stackVec y) (t, i) :=
  rfl

/-- Evaluation of `linearControlInput`. -/
@[simp, grind =]
lemma linearControlInput_apply (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (y : Fin (T + 1) → Fin n_y → ℝ) (t : Fin (T + 1)) (i : Fin n_u) :
    linearControlInput K y t i = (K *ᵥ stackVec y) (t, i) :=
  rfl

/-- Stacked form $\mathbf{u} = \mathbf{K} \mathbf{y}$ of `linearControlInput`. -/
@[simp]
lemma stackVec_linearControlInput
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (y : Fin (T + 1) → Fin n_y → ℝ) :
    stackVec (linearControlInput K y) = K *ᵥ stackVec y :=
  rfl

/-- When $\mathbf{K}$ is `(n_u, n_y)`-block-lower-triangular, `linearControlInput K y t` depends
only on $y_\tau$ for $\tau \le t$: $u_t = \sum_{\tau \le t} K_{(t, \tau)} y_\tau$
(`\eqref{eq:controller:linear}`). -/
theorem linearControlInput_eq_sum_of_isBlockLowerTriangular
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular) (y : Fin (T + 1) → Fin n_y → ℝ) (t : Fin (T + 1)) :
    linearControlInput K y t =
      ∑ τ : Fin (T + 1), if τ ≤ t then
        (K.submatrix (fun i ↦ (t, i)) (fun j ↦ (τ, j))) *ᵥ y τ
      else 0 := by
  ext i
  simp only [linearControlInput_apply, mulVec, dotProduct, stackVec_apply, Fintype.sum_prod_type,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ ≤ t
  · simp [hτ, mulVec, dotProduct]
  · have hlt : t < τ := lt_of_not_ge hτ
    simp only [hτ, ↓reduceIte, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hK t τ i j hlt, zero_mul]

/-- Causal closed-loop state table indexed by prefix step $m \in \mathbb{N}$ and time $s \in
\mathbb{N}$. -/
def closedLoopTable (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    ℕ → ℕ → Fin n_x → ℝ :=
  Nat.rec (fun s ↦ if s = 0 then x₀ else 0)
    (fun k prev s ↦
      if s = k + 1 then
        if hk : k < T then
          sys.A ⟨k, hk⟩ *ᵥ prev k +
            sys.B ⟨k, hk⟩ *ᵥ (fun i ↦ ∑ τ : Fin (T + 1), if τ.val ≤ k then
              ∑ j : Fin n_y, K (⟨k, Nat.lt_succ_of_lt hk⟩, i) (τ, j) *
                (sys.C τ *ᵥ prev τ.val + v τ) j else 0) +
            w ⟨k, hk⟩
        else 0
      else prev s)

private lemma closedLoopTable_succ_of_le (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    {t s : ℕ} (hs : s ≤ t) :
    closedLoopTable sys K x₀ w v (t + 1) s = closedLoopTable sys K x₀ w v t s := by
  have hne : s ≠ t + 1 := by omega
  simp [closedLoopTable, hne]

private lemma closedLoopTable_eq_of_le (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    {s t : ℕ} (hst : s ≤ t) :
    closedLoopTable sys K x₀ w v t s = closedLoopTable sys K x₀ w v s s := by
  induction t with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · have hle : s ≤ t := Nat.lt_succ_iff.mp hlt
      rw [closedLoopTable_succ_of_le sys K x₀ w v hle, ih hle]

/-- Closed-loop state trajectory generated by `sys` and block-lower-triangular feedback `K` from
initial state `x₀`, process noise `w`, and measurement noise `v`. -/
def LtvPlant.closedLoopState (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ)
    (t : Fin (T + 1)) : Fin n_x → ℝ :=
  closedLoopTable sys K x₀ w v t.val t.val

/-- Definitional unfolding of `LtvPlant.closedLoopState`. -/
lemma LtvPlant.closedLoopState_def (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    sys.closedLoopState K x₀ w v = fun t ↦ closedLoopTable sys K x₀ w v t.val t.val :=
  rfl

/-- Closed-loop output trajectory $y_t = C_t x_t + v_t$. -/
def LtvPlant.closedLoopOutput (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    Fin (T + 1) → Fin n_y → ℝ :=
  sys.outputTrajectory (sys.closedLoopState K x₀ w v) v

/-- Definitional unfolding of `LtvPlant.closedLoopOutput`. -/
lemma LtvPlant.closedLoopOutput_def (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    sys.closedLoopOutput K x₀ w v = sys.outputTrajectory (sys.closedLoopState K x₀ w v) v :=
  rfl

/-- Closed-loop control input trajectory $u = \mathbf{K} y$. -/
def LtvPlant.closedLoopInput (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    Fin (T + 1) → Fin n_u → ℝ :=
  linearControlInput K (sys.closedLoopOutput K x₀ w v)

/-- Definitional unfolding of `LtvPlant.closedLoopInput`. -/
lemma LtvPlant.closedLoopInput_def (sys : LtvPlant T n_x n_u n_y)
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    sys.closedLoopInput K x₀ w v = linearControlInput K (sys.closedLoopOutput K x₀ w v) :=
  rfl

/-- For any `(n_u, n_y)`-block-lower-triangular matrix `K`, the triple
`(closedLoopState, closedLoopOutput, closedLoopInput)` satisfies the closed-loop dynamics and
feedback law. -/
theorem LtvPlant.closedLoop_spec (sys : LtvPlant T n_x n_u n_y)
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    sys.IsDynamicsTrajectory x₀ w v
        (sys.closedLoopState K x₀ w v)
        (sys.closedLoopOutput K x₀ w v)
        (sys.closedLoopInput K x₀ w v) ∧
      sys.closedLoopInput K x₀ w v = linearControlInput K (sys.closedLoopOutput K x₀ w v) := by
  refine ⟨⟨rfl, fun t ↦ ?_, fun _ ↦ rfl⟩, rfl⟩
  have hstep_u :
      (fun i ↦ ∑ τ : Fin (T + 1), if τ.val ≤ t.val then
        ∑ j : Fin n_y, K (⟨t.val, Nat.lt_succ_of_lt t.isLt⟩, i) (τ, j) *
          (sys.C τ *ᵥ closedLoopTable sys K x₀ w v t.val τ.val + v τ) j else 0) =
      sys.closedLoopInput K x₀ w v t.castSucc := by
    ext i
    rw [LtvPlant.closedLoopInput_def, linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ.val ≤ t.val
    · have hτ_fin : τ ≤ t.castSucc := Fin.le_def.mpr hτ
      have hcast_eq : (⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ : Fin (T + 1)) = t.castSucc := rfl
      simp only [hτ, ↓reduceIte, hτ_fin, mulVec, dotProduct, submatrix_apply,
        LtvPlant.closedLoopOutput_def, LtvPlant.outputTrajectory_apply,
        LtvPlant.closedLoopState_def, Pi.add_apply, hcast_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [closedLoopTable_eq_of_le sys K x₀ w v hτ]
    · have hτ_fin : ¬ τ ≤ t.castSucc := fun h ↦ hτ (Fin.le_def.mp h)
      simp [hτ, hτ_fin]
  have hcast_eq : (⟨t.val, t.isLt⟩ : Fin T) = t := Fin.eta t t.isLt
  simp only [LtvPlant.closedLoopState, Fin.val_succ, closedLoopTable, ↓reduceIte, t.isLt,
    ↓reduceDIte, Fin.val_castSucc, hcast_eq]
  exact congrArg (· + w t) (congrArg (_ + sys.B t *ᵥ ·) hstep_u)

/-- Well-posedness of block-lower-triangular feedback: for any `(n_u, n_y)`-block-lower-triangular
`K` and disturbances `(x₀, w, v)`, there exists a unique closed-loop trajectory `(x, y, u)`. -/
theorem LtvPlant.existsUnique_closedLoop (sys : LtvPlant T n_x n_u n_y)
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ) (v : Fin (T + 1) → Fin n_y → ℝ) :
    ∃! traj : (Fin (T + 1) → Fin n_x → ℝ) × (Fin (T + 1) → Fin n_y → ℝ) ×
        (Fin (T + 1) → Fin n_u → ℝ),
      sys.IsDynamicsTrajectory x₀ w v traj.1 traj.2.1 traj.2.2 ∧
        traj.2.2 = linearControlInput K traj.2.1 := by
  refine ⟨(sys.closedLoopState K x₀ w v, sys.closedLoopOutput K x₀ w v,
      sys.closedLoopInput K x₀ w v), sys.closedLoop_spec hK x₀ w v, ?_⟩
  rintro ⟨x, y, u⟩ ⟨⟨hx0, hxstep, hy⟩, hu⟩
  dsimp only at hx0 hxstep hy hu
  have hspec := sys.closedLoop_spec hK x₀ w v
  have hprefix : ∀ (k : ℕ) (hk : k < T + 1),
      x ⟨k, hk⟩ = sys.closedLoopState K x₀ w v ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro hk
        have h0 : (⟨0, hk⟩ : Fin (T + 1)) = 0 := rfl
        rw [h0, hx0, hspec.1.1]
      | succ m =>
        intro hm
        have hmT : m < T := Nat.lt_of_succ_lt_succ hm
        have hxm : x ⟨m, Nat.lt_succ_of_lt hmT⟩ =
            sys.closedLoopState K x₀ w v ⟨m, Nat.lt_succ_of_lt hmT⟩ :=
          ih m (Nat.lt_succ_self m) (Nat.lt_succ_of_lt hmT)
        have hum : u ⟨m, Nat.lt_succ_of_lt hmT⟩ =
            sys.closedLoopInput K x₀ w v ⟨m, Nat.lt_succ_of_lt hmT⟩ := by
          rw [hu, hspec.2]
          ext i
          rw [linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
            linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
            Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hτ : τ ≤ ⟨m, Nat.lt_succ_of_lt hmT⟩
          · have hτm : τ.val ≤ m := Fin.le_def.mp hτ
            have hτ_lt : τ.val < T + 1 := Nat.lt_succ_of_lt (lt_of_le_of_lt hτm hmT)
            have hτ_eq : τ = ⟨τ.val, hτ_lt⟩ := Fin.ext rfl
            have hxτ := ih τ.val (Nat.lt_succ_of_le hτm) hτ_lt
            rw [hy τ, hspec.1.2.2 τ, hτ_eq, hxτ]
          · simp [hτ]
        have hstep_m := hxstep ⟨m, hmT⟩
        have hspec_m := hspec.1.2.1 ⟨m, hmT⟩
        have hm_cast : (⟨m, hmT⟩ : Fin T).castSucc = ⟨m, Nat.lt_succ_of_lt hmT⟩ := rfl
        have hm_succ : (⟨m, hmT⟩ : Fin T).succ = ⟨m + 1, hm⟩ := rfl
        rw [hm_succ, hm_cast] at hstep_m hspec_m
        rw [hstep_m, hspec_m, hxm, hum]
  have hx : x = sys.closedLoopState K x₀ w v := funext fun t ↦ hprefix t.val t.isLt
  have hy' : y = sys.closedLoopOutput K x₀ w v :=
    funext fun t ↦ by rw [hy t, hspec.1.2.2 t, hx]
  have hu' : u = sys.closedLoopInput K x₀ w v := by
    rw [hu, hspec.2, hy']
  simp only [Prod.mk.injEq]
  exact ⟨hx, hy', hu'⟩

/-- Causal invariance with respect to final measurement noise $v_T$: for $t < T$, the closed-loop
state $x_t$ and control input $u_t$ do not depend on $v_T$. -/
theorem LtvPlant.closedLoop_lt_indep_last (sys : LtvPlant T n_x n_u n_y)
    {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    (hK : K.IsBlockLowerTriangular)
    (x₀ : Fin n_x → ℝ) (w : Fin T → Fin n_x → ℝ)
    (v₁ v₂ : Fin (T + 1) → Fin n_y → ℝ)
    (hv : ∀ t : Fin T, v₁ t.castSucc = v₂ t.castSucc) :
    (∀ t : Fin T, sys.closedLoopState K x₀ w v₁ t.castSucc =
        sys.closedLoopState K x₀ w v₂ t.castSucc) ∧
      (∀ t : Fin T, sys.closedLoopInput K x₀ w v₁ t.castSucc =
        sys.closedLoopInput K x₀ w v₂ t.castSucc) := by
  have hspec₁ := sys.closedLoop_spec hK x₀ w v₁
  have hspec₂ := sys.closedLoop_spec hK x₀ w v₂
  have hpref : ∀ (m : ℕ) (hm : m < T),
      sys.closedLoopState K x₀ w v₁ ⟨m, Nat.lt_succ_of_lt hm⟩ =
        sys.closedLoopState K x₀ w v₂ ⟨m, Nat.lt_succ_of_lt hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        intro _
        have h0 : (⟨0, (0 : Fin (T + 1)).isLt⟩ : Fin (T + 1)) = 0 := rfl
        rw [h0, hspec₁.1.1, hspec₂.1.1]
      | succ k =>
        intro hk
        have hk' : k < T := Nat.lt_of_succ_lt hk
        let tk : Fin T := ⟨k, hk'⟩
        have hxk : sys.closedLoopState K x₀ w v₁ tk.castSucc =
            sys.closedLoopState K x₀ w v₂ tk.castSucc :=
          ih k (Nat.lt_succ_self k) hk'
        have huk : sys.closedLoopInput K x₀ w v₁ tk.castSucc =
            sys.closedLoopInput K x₀ w v₂ tk.castSucc := by
          rw [hspec₁.2, hspec₂.2]
          ext i
          rw [linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
            linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
            Finset.sum_apply, Finset.sum_apply]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hτ : τ ≤ tk.castSucc
          · have hτk : τ.val ≤ k := Fin.le_def.mp hτ
            have hτT : τ.val < T := lt_of_le_of_lt hτk hk'
            have hτ_eq : τ = (⟨τ.val, hτT⟩ : Fin T).castSucc := Fin.ext rfl
            have hxτ : sys.closedLoopState K x₀ w v₁ τ = sys.closedLoopState K x₀ w v₂ τ := by
              rw [hτ_eq]
              exact ih τ.val (Nat.lt_succ_of_le hτk) hτT
            have hvτ : v₁ τ = v₂ τ := by
              rw [hτ_eq]
              exact hv ⟨τ.val, hτT⟩
            rw [hspec₁.1.2.2 τ, hspec₂.1.2.2 τ, hxτ, hvτ]
          · simp [hτ]
        have hstep₁ := hspec₁.1.2.1 tk
        have hstep₂ := hspec₂.1.2.1 tk
        have hsucc_eq : tk.succ = ⟨k + 1, Nat.lt_succ_of_lt hk⟩ := rfl
        rw [← hsucc_eq, hstep₁, hstep₂, hxk, huk]
  have hx_lt : ∀ t : Fin T, sys.closedLoopState K x₀ w v₁ t.castSucc =
      sys.closedLoopState K x₀ w v₂ t.castSucc := fun t ↦ hpref t.val t.isLt
  refine ⟨hx_lt, fun t ↦ ?_⟩
  rw [hspec₁.2, hspec₂.2]
  ext i
  rw [linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
    linearControlInput_eq_sum_of_isBlockLowerTriangular hK,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : τ ≤ t.castSucc
  · have hτT : τ.val < T := lt_of_le_of_lt (Fin.le_def.mp hτ) t.isLt
    have hτ_eq : τ = (⟨τ.val, hτT⟩ : Fin T).castSucc := Fin.ext rfl
    have hxτ : sys.closedLoopState K x₀ w v₁ τ = sys.closedLoopState K x₀ w v₂ τ := by
      rw [hτ_eq]
      exact hx_lt ⟨τ.val, hτT⟩
    have hvτ : v₁ τ = v₂ τ := by
      rw [hτ_eq]
      exact hv ⟨τ.val, hτT⟩
    rw [hspec₁.1.2.2 τ, hspec₂.1.2.2 τ, hxτ, hvτ]
  · simp [hτ]

/-- Safety predicate for an `EncoderDecoder` controller on `sys` with constraint sets
`(X, W, V, U)` (`Problem \ref{prob:encoderDecoder}`): `ed.t` is monotone ($0 \le t_1 \le \dots \le
t_r \le T$) and the closed-loop system satisfies `Constraint \ref{constraint:safety}`. -/
def EncoderDecoder.IsSafe (ed : EncoderDecoder T n_u n_y r) (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) : Prop :=
  Monotone ed.t ∧
    IsSafeTrajectory X W V U fun x₀ w v ↦
      (sys.closedLoopState (ed.decoderMatrix * ed.encoderMatrix) x₀ w v,
        sys.closedLoopInput (ed.decoderMatrix * ed.encoderMatrix) x₀ w v)

/-- Definitional unfolding of `EncoderDecoder.IsSafe`. -/
lemma EncoderDecoder.isSafe_def (ed : EncoderDecoder T n_u n_y r) (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) :
    ed.IsSafe sys X W V U =
      (Monotone ed.t ∧
        IsSafeTrajectory X W V U fun x₀ w v ↦
          (sys.closedLoopState (ed.decoderMatrix * ed.encoderMatrix) x₀ w v,
            sys.closedLoopInput (ed.decoderMatrix * ed.encoderMatrix) x₀ w v)) :=
  rfl

/-- Characterization of `EncoderDecoder.IsSafe`. -/
@[simp, grind =]
lemma EncoderDecoder.isSafe_iff (ed : EncoderDecoder T n_u n_y r) (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) :
    ed.IsSafe sys X W V U ↔
      Monotone ed.t ∧
        IsSafeTrajectory X W V U fun x₀ w v ↦
          (sys.closedLoopState (ed.decoderMatrix * ed.encoderMatrix) x₀ w v,
            sys.closedLoopInput (ed.decoderMatrix * ed.encoderMatrix) x₀ w v) :=
  Iff.rfl

/-- Feasibility of sending $r$ messages in `Problem \ref{prob:encoderDecoder}`. -/
def AdmitsSafeEncoderDecoder (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) (r : ℕ) : Prop :=
  ∃ ed : EncoderDecoder T n_u n_y r, ed.IsSafe sys X W V U

/-- Definitional unfolding of `AdmitsSafeEncoderDecoder`. -/
lemma admitsSafeEncoderDecoder_def (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) (r : ℕ) :
    AdmitsSafeEncoderDecoder sys X W V U r =
      ∃ ed : EncoderDecoder T n_u n_y r, ed.IsSafe sys X W V U :=
  rfl

/-- Minimum number $r$ of sensor-to-actuator messages (`Problem \ref{prob:encoderDecoder}`). -/
noncomputable def minMessageCount (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) : ℕ :=
  sInf {r : ℕ | AdmitsSafeEncoderDecoder sys X W V U r}

/-- Definitional unfolding of `minMessageCount`. -/
lemma minMessageCount_def (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ)) :
    minMessageCount sys X W V U = sInf {r : ℕ | AdmitsSafeEncoderDecoder sys X W V U r} :=
  rfl

/-- Upper bound on `minMessageCount` from any feasible encoder-decoder controller. -/
theorem minMessageCount_le (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    {r : ℕ} (hr : AdmitsSafeEncoderDecoder sys X W V U r) :
    minMessageCount sys X W V U ≤ r :=
  Nat.sInf_le hr

/-- Whenever at least one safe encoder-decoder exists, `minMessageCount` is itself achieved by a
safe encoder-decoder controller. -/
theorem admitsSafeEncoderDecoder_minMessageCount (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    (hne : ∃ r : ℕ, AdmitsSafeEncoderDecoder sys X W V U r) :
    AdmitsSafeEncoderDecoder sys X W V U (minMessageCount sys X W V U) :=
  Nat.sInf_mem (s := {r : ℕ | AdmitsSafeEncoderDecoder sys X W V U r}) hne

/-- Safety predicate for a linear output-feedback matrix `K` (`\eqref{eq:min_rank_K}`). -/
def IsSafeLinearController (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) : Prop :=
  IsSafeTrajectory X W V U fun x₀ w v ↦
    (sys.closedLoopState K x₀ w v, sys.closedLoopInput K x₀ w v)

/-- Definitional unfolding of `IsSafeLinearController`. -/
lemma isSafeLinearController_def (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    IsSafeLinearController sys X W V U K =
      IsSafeTrajectory X W V U fun x₀ w v ↦
        (sys.closedLoopState K x₀ w v, sys.closedLoopInput K x₀ w v) :=
  rfl

/-- Admissibility of a block-lower-triangular safe linear controller `K` (`\eqref{eq:min_rank_K}`).
-/
def AdmitsSafeLinearController (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) : Prop :=
  K.IsBlockLowerTriangular ∧ IsSafeLinearController sys X W V U K

/-- Definitional unfolding of `AdmitsSafeLinearController`. -/
lemma admitsSafeLinearController_def (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    AdmitsSafeLinearController sys X W V U K =
      (K.IsBlockLowerTriangular ∧ IsSafeLinearController sys X W V U K) :=
  rfl

/-- Characterization of `AdmitsSafeLinearController`. -/
@[simp, grind =]
lemma admitsSafeLinearController_iff (sys : LtvPlant T n_x n_u n_y)
    (X : Fin (T + 1) → Set (Fin n_x → ℝ)) (W : Fin T → Set (Fin n_x → ℝ))
    (V : Fin T → Set (Fin n_y → ℝ)) (U : Fin T → Set (Fin n_u → ℝ))
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) :
    AdmitsSafeLinearController sys X W V U K ↔
      K.IsBlockLowerTriangular ∧ IsSafeLinearController sys X W V U K :=
  Iff.rfl

/-- Causal factorization of an `(n_u, n_y)`-block-lower-triangular matrix `K` with band `r`
(`Definition 1`): $\mathbf{K} = \mathbf{D} \mathbf{E}$ where $(\mathbf{D}, \mathbf{E})$ satisfies
`IsCausalEncoderDecoder t D E` for a monotone transmission schedule $0 \le t_1 \le \dots \le t_r
\le T$. -/
def IsCausalFactorization (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (r : ℕ) (D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ) : Prop :=
  K.IsBlockLowerTriangular ∧ K = D * E ∧
    ∃ t : Fin r → Fin (T + 1), Monotone t ∧ IsCausalEncoderDecoder t D E

/-- Definitional unfolding of `IsCausalFactorization`. -/
lemma isCausalFactorization_def (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (r : ℕ) (D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ) :
    IsCausalFactorization K r D E =
      (K.IsBlockLowerTriangular ∧ K = D * E ∧
        ∃ t : Fin r → Fin (T + 1), Monotone t ∧ IsCausalEncoderDecoder t D E) :=
  rfl

/-- Characterization of `IsCausalFactorization`. -/
@[simp, grind =]
lemma isCausalFactorization_iff {K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ}
    {r : ℕ} {D : Matrix (Fin (T + 1) × Fin n_u) (Fin r) ℝ}
    {E : Matrix (Fin r) (Fin (T + 1) × Fin n_y) ℝ} :
    IsCausalFactorization K r D E ↔
      K.IsBlockLowerTriangular ∧ K = D * E ∧
        ∃ t : Fin r → Fin (T + 1), Monotone t ∧ IsCausalEncoderDecoder t D E :=
  Iff.rfl

/-- Existence of a causal factorization of `K` with band `r` (`Definition 1`). -/
def AdmitsCausalFactorization (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ)
    (r : ℕ) : Prop :=
  ∃ D E, IsCausalFactorization K r D E

/-- Definitional unfolding of `AdmitsCausalFactorization`. -/
lemma admitsCausalFactorization_def
    (K : Matrix (Fin (T + 1) × Fin n_u) (Fin (T + 1) × Fin n_y) ℝ) (r : ℕ) :
    AdmitsCausalFactorization K r = ∃ D E, IsCausalFactorization K r D E :=
  rfl

end LinearFeedback

/-! ### 4. Motivating example (`Example \ref{example:minimizing_messages}`) -/

section MotivatingExample

/-- The $4 \times 4$ lower-triangular SISO gain matrix from
`Example \ref{example:minimizing_messages}`. -/
def exampleGainMatrix : Matrix (Fin 4 × Fin 1) (Fin 4 × Fin 1) ℝ :=
  Matrix.of fun p q ↦
    match p.1.val, q.1.val with
    | 0, 0 => 5
    | 1, 0 => 10
    | 2, 1 => 3
    | 2, 2 => 4
    | 3, 0 => 15
    | 3, 1 => 6
    | 3, 2 => 8
    | _, _ => 0

/-- The $4 \times 2$ causal decoder matrix from `Example \ref{example:minimizing_messages}`. -/
def exampleDecoderMatrix : Matrix (Fin 4 × Fin 1) (Fin 2) ℝ :=
  Matrix.of fun p k ↦
    match p.1.val, k.val with
    | 0, 0 => 1
    | 1, 0 => 2
    | 2, 1 => 1
    | 3, 0 => 3
    | 3, 1 => 2
    | _, _ => 0

/-- The $2 \times 4$ causal encoder matrix from `Example \ref{example:minimizing_messages}`. -/
def exampleEncoderMatrix : Matrix (Fin 2) (Fin 4 × Fin 1) ℝ :=
  Matrix.of fun k q ↦
    match k.val, q.1.val with
    | 0, 0 => 5
    | 1, 1 => 3
    | 1, 2 => 4
    | _, _ => 0

/-- Verification of `Example \ref{example:minimizing_messages}`: `exampleGainMatrix` is
`(1, 1)`-block-lower-triangular, admits the band-$2$ causal factorization
`(exampleDecoderMatrix, exampleEncoderMatrix)` with transmission times $t_1 = 0, t_2 = 2$, and has
rank $2$ (no band-$r$ causal factorization exists for $r < 2$). -/
theorem example_minimizing_messages :
    exampleGainMatrix.IsBlockLowerTriangular ∧
      IsCausalFactorization exampleGainMatrix 2 exampleDecoderMatrix exampleEncoderMatrix ∧
      exampleGainMatrix.rank = 2 ∧
      ∀ r < 2, ¬ AdmitsCausalFactorization exampleGainMatrix r := by
  have hK : exampleGainMatrix.IsBlockLowerTriangular := by
    intro t τ i j hlt
    fin_cases t <;> fin_cases τ <;> simp at hlt ⊢ <;> rfl
  have hmul : exampleGainMatrix = exampleDecoderMatrix * exampleEncoderMatrix := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply]
    fin_cases t <;> fin_cases τ <;> simp [exampleGainMatrix, exampleDecoderMatrix,
      exampleEncoderMatrix, Fin.sum_univ_two] <;> norm_num
  let sched : Fin 2 → Fin 4 := fun k ↦ if k.val = 0 then 0 else 2
  have hmono : Monotone sched := by
    intro k₁ k₂ hle
    fin_cases k₁ <;> fin_cases k₂ <;> simp [sched] at hle ⊢
  have hcausal : IsCausalEncoderDecoder sched exampleDecoderMatrix exampleEncoderMatrix := by
    refine ⟨fun k τ j hlt ↦ ?_, fun k t' i hlt ↦ ?_⟩
    · fin_cases k <;> fin_cases τ <;> fin_cases j <;> simp [sched] at hlt ⊢ <;> rfl
    · fin_cases k <;> fin_cases t' <;> fin_cases i <;> simp [sched] at hlt ⊢ <;> rfl
  have hcf : IsCausalFactorization exampleGainMatrix 2 exampleDecoderMatrix exampleEncoderMatrix :=
    ⟨hK, hmul, sched, hmono, hcausal⟩
  have hrank_le : exampleGainMatrix.rank ≤ 2 := by
    rw [hmul]
    exact (Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_le_card_height exampleEncoderMatrix).trans (by simp))
  have hrank_ge : 2 ≤ exampleGainMatrix.rank := by
    let rows : Fin 2 → Fin 4 × Fin 1 := fun k ↦ if k.val = 0 then (0, 0) else (2, 0)
    have hli : LinearIndependent ℝ (exampleGainMatrix.submatrix rows id).row := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hc0 := congrFun hc (0, 0)
      have hc1 := congrFun hc (1, 0)
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, row_apply, submatrix_apply,
        id_eq, smul_eq_mul, Pi.zero_apply, rows, exampleGainMatrix, of_apply, Fin.val_zero,
        Fin.val_one] at hc0 hc1
      fin_cases k <;> norm_num at hc0 hc1 ⊢ <;> linarith
    have hcard : (exampleGainMatrix.submatrix rows id).rank = 2 := by
      rw [LinearIndependent.rank_matrix hli]
      simp
    calc 2 = (exampleGainMatrix.submatrix rows id).rank := hcard.symm
      _ ≤ exampleGainMatrix.rank := Matrix.rank_submatrix_le _ _ _
  have hrank : exampleGainMatrix.rank = 2 := le_antisymm hrank_le hrank_ge
  refine ⟨hK, hcf, hrank, ?_⟩
  rintro r hr ⟨D, E, _, hDE, _⟩
  have hle : exampleGainMatrix.rank ≤ r := by
    rw [hDE]
    exact (Matrix.rank_mul_le_right D E).trans ((Matrix.rank_le_card_height E).trans (by simp))
  omega

end MotivatingExample

end Papers.arxiv_2311_08998
