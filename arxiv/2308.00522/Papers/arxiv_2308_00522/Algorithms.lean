module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.Preliminaries

import Mathlib.Tactic.Positivity

/-!
# Federated Adaptive Optimizers and the FedLADA Algorithm

Formalization of the general adaptive update (Eq. (2)), Algorithm 1 (Global Federated Adaptive),
Algorithm 2 (Local Federated Adaptive), and Algorithm 3
(FedLADA), together with the exact local momentum expansion,
global offset recursion (Eqs. (3)–(4)), auxiliary sequence update (Lemma B.8), and second-order
momentum monotonicity and AMSGrad telescoping bounds
from `arXiv:2308.00522v1` (reusing the state and hyperparameter records in `Defs.lean`).

## Main declarations

- **General adaptive update (`src/method.tex:71-80`, Eq. (2))**:
  `Papers.arxiv_2308_00522.adaptiveUpdate`.
- **Algorithm 1: Global Federated Adaptive (`\label{global}`, `src/method.tex:4-29`)**:
  `Papers.arxiv_2308_00522.localSGDRollout`, `Papers.arxiv_2308_00522.localSGDOffset`,
  `Papers.arxiv_2308_00522.localSGDOffset_eq_smul_sum`,
  `Papers.arxiv_2308_00522.globalFedAdaptiveRound`,
  `Papers.arxiv_2308_00522.globalFedAdaptiveRollout`.
- **Algorithm 2: Local Federated Adaptive (`\label{local}`, `src/method.tex:42-67`)**:
  `Papers.arxiv_2308_00522.localAdaptiveStep`,
  `Papers.arxiv_2308_00522.localAdaptiveRollout`,
  `Papers.arxiv_2308_00522.localAdaptiveOffset`,
  `Papers.arxiv_2308_00522.localAdaptiveOffset_eq_smul_sum`,
  `Papers.arxiv_2308_00522.localFedAdaptiveRound`,
  `Papers.arxiv_2308_00522.localFedAdaptiveRollout`.
- **Algorithm 3: FedLADA (`\label{algorithm_fedLada}`, `src/method.tex:106-148`)**:
  `Papers.arxiv_2308_00522.fedLADALocalInit`,
  `Papers.arxiv_2308_00522.fedLADALocalStep`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout`,
  `Papers.arxiv_2308_00522.fedLADAGlobalInit`,
  `Papers.arxiv_2308_00522.fedLADARoundStep`,
  `Papers.arxiv_2308_00522.fedLADARollout`,
  `Papers.arxiv_2308_00522.closedLoopLocalRollout`,
  `Papers.arxiv_2308_00522.closedLoopFeedback`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_closedLoopFeedback`,
  `Papers.arxiv_2308_00522.closedLoopGlobalRollout`,
  `Papers.arxiv_2308_00522.closedLoopGlobalFeedback`,
  `Papers.arxiv_2308_00522.fedLADARollout_closedLoopGlobalFeedback`.
- **Structural identities and Lemma B.8**:
  `Papers.arxiv_2308_00522.fedLADALocalRollout_m_eq_sum`,
  `Papers.arxiv_2308_00522.linfNorm_fedLADALocalRollout_m_le`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_offset_eq_sum`,
  `Papers.arxiv_2308_00522.fedLADARoundStep_g_a_eq`,
  `Papers.arxiv_2308_00522.norm_fedLADARoundStep_g_a_sq_le`,
  `Papers.arxiv_2308_00522.fedLADARollout_x_sub_xPrev`,
  `Papers.arxiv_2308_00522.fedLADARollout_x_sub_z`,
  `Papers.arxiv_2308_00522.fedLADARoundStep_z_eq`,
  `Papers.arxiv_2308_00522.fedLADARollout_z_succ`.
- **Second-order momentum monotonicity and AMSGrad bounds**:
  `Papers.arxiv_2308_00522.fedLADALocalRollout_vHat_mono`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_vartheta_antitone`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_vHat_ge_of_init`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_vHat_le_of_init`,
  `Papers.arxiv_2308_00522.fedLADALocalRollout_vartheta_bounds`,
  `Papers.arxiv_2308_00522.inv_sqrt_sub_sq_le_div_pow_four`,
  `Papers.arxiv_2308_00522.abs_inv_sqrt_sub_le_div_two_mul_pow_three`.

## Source correspondence

- `src/method.tex:4-29`: Algorithm 1 (Global Federated Adaptive).
- `src/method.tex:42-67`: Algorithm 2 (Local Federated Adaptive).
- `src/method.tex:71-80`: General adaptive update (Eq. (2)).
- `src/method.tex:106-148`: Algorithm 3 (FedLADA) and global offset
  identities (Eqs. (3)–(4)).
- `src/convergence_analysis.tex:21-35`: Momentum `ℓ_∞` bound, monotonicity of `v̂_{i,τ}^t`, and
  two-sided bounds on `ϑ_{i,τ}^t`.
- `src/appendix.tex:192-214`: Auxiliary sequence `z^t` and Lemma B.8.
- `src/appendix.tex:276-284, 500-503, 553-559`: AMSGrad reciprocal-square-root difference bounds
  and global offset norm recursion.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ### General adaptive optimizer update (`src/method.tex:71-80`, Eq. (2)) -/

section GeneralAdaptive

variable {d : ℕ}

/-- One step of the general adaptive update (`src/method.tex:71-80`, Eq. (2)):
`m_{t+1} = (1 - β_t) • m_t + β_t • g_t`,
`v_{t+1} = (1 - β₂) • v_t + β₂ • (g_t ⊙ g_t)`,
`v̂_{t+1} = h_t(v_{t+1}, v̂_t)`, and
`x_{t+1} = x_t - η_t • (m_{t+1} / √v̂_{t+1})`. -/
def adaptiveUpdate (β_t β₂ η_t : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_t : EuclideanSpace ℝ (Fin d)) : AdaptiveState d :=
  let mNext := (1 - β_t) • st.m + β_t • g_t
  let vNext := (1 - β₂) • st.v + β₂ • vecSq g_t
  let vHatNext := h_t vNext st.vHat
  let xNext := st.x - η_t • vecDiv mNext (vecSqrt vHatNext)
  ⟨xNext, mNext, vNext, vHatNext⟩

/-- Definitional unfolding of `adaptiveUpdate`. -/
theorem adaptiveUpdate_def (β_t β₂ η_t : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_t : EuclideanSpace ℝ (Fin d)) :
    adaptiveUpdate β_t β₂ η_t h_t st g_t =
      let mNext := (1 - β_t) • st.m + β_t • g_t
      let vNext := (1 - β₂) • st.v + β₂ • vecSq g_t
      let vHatNext := h_t vNext st.vHat
      ⟨st.x - η_t • vecDiv mNext (vecSqrt vHatNext), mNext, vNext, vHatNext⟩ := rfl

@[simp, grind =]
theorem adaptiveUpdate_m (β_t β₂ η_t : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_t : EuclideanSpace ℝ (Fin d)) :
    (adaptiveUpdate β_t β₂ η_t h_t st g_t).m = (1 - β_t) • st.m + β_t • g_t := rfl

@[simp, grind =]
theorem adaptiveUpdate_v (β_t β₂ η_t : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_t : EuclideanSpace ℝ (Fin d)) :
    (adaptiveUpdate β_t β₂ η_t h_t st g_t).v = (1 - β₂) • st.v + β₂ • vecSq g_t := rfl

@[simp, grind =]
theorem adaptiveUpdate_vHat (β_t β₂ η_t : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_t : EuclideanSpace ℝ (Fin d)) :
    (adaptiveUpdate β_t β₂ η_t h_t st g_t).vHat =
      h_t ((1 - β₂) • st.v + β₂ • vecSq g_t) st.vHat := rfl

@[simp, grind =]
theorem adaptiveUpdate_x (β_t β₂ η_t : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_t : EuclideanSpace ℝ (Fin d)) :
    (adaptiveUpdate β_t β₂ η_t h_t st g_t).x =
      st.x - η_t • vecDiv ((adaptiveUpdate β_t β₂ η_t h_t st g_t).m)
        (vecSqrt (adaptiveUpdate β_t β₂ η_t h_t st g_t).vHat) := rfl

end GeneralAdaptive

/-! ### Algorithm 1: Global Federated Adaptive (`\label{global}`, `src/method.tex:4-29`) -/

section GlobalFederatedAdaptive

variable {m d : ℕ}

/-- Local SGD trajectory on a client in Algorithm 1 (`\label{global}`, `src/method.tex:14-18`):
`x_{i,0}^t = x^t` and `x_{i,τ+1}^t = x_{i,τ}^t - η_l • g_{i,τ}^t`. -/
def localSGDRollout (η_l : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x_init
  | τ + 1 => localSGDRollout η_l x_init g τ - η_l • g τ

/-- Definitional unfolding of `localSGDRollout`. -/
theorem localSGDRollout_def (η_l : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ) :
    localSGDRollout η_l x_init g τ = match τ with
      | 0 => x_init
      | k + 1 => localSGDRollout η_l x_init g k - η_l • g k := by
  cases τ <;> rfl

@[simp, grind =]
theorem localSGDRollout_zero (η_l : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    localSGDRollout η_l x_init g 0 = x_init := rfl

@[simp, grind =]
theorem localSGDRollout_succ (η_l : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ) :
    localSGDRollout η_l x_init g (τ + 1) =
      localSGDRollout η_l x_init g τ - η_l • g τ := rfl

/-- Local offset communicated to the server in Algorithm 1 (`src/method.tex:19`):
`ĝ_i^t = x_{i,0}^t - x_{i,K}^t`. -/
def localSGDOffset (η_l : ℝ) (K : ℕ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x_init - localSGDRollout η_l x_init g K

/-- Definitional unfolding of `localSGDOffset`. -/
theorem localSGDOffset_def (η_l : ℝ) (K : ℕ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    localSGDOffset η_l K x_init g = x_init - localSGDRollout η_l x_init g K := rfl

/-- Closed-form sum of local SGD gradients for `localSGDOffset`:
`ĝ_i^t = x_{i,0}^t - x_{i,K}^t = η_l • ∑_{τ=0}^{K-1} g_{i,τ}^t`. -/
theorem localSGDOffset_eq_smul_sum (η_l : ℝ) (K : ℕ) (x_init : EuclideanSpace ℝ (Fin d))
    (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    localSGDOffset η_l K x_init g = η_l • ∑ τ ∈ Finset.range K, g τ := by
  rw [localSGDOffset_def]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [localSGDRollout_succ, Finset.sum_range_succ, smul_add, ← ih]
    abel

/-- One communication round of Algorithm 1 (Global Federated Adaptive,
`src/method.tex:11-26`). -/
def globalFedAdaptiveRound (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_t : Finset (Fin m)) (st : AdaptiveState d)
    (g : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : AdaptiveState d :=
  let gHat_t := serverAverage S_t fun i ↦ localSGDOffset η_l K st.x (g i)
  adaptiveUpdate β₁ β₂ η_g h_t st gHat_t

/-- Definitional unfolding of `globalFedAdaptiveRound`. -/
theorem globalFedAdaptiveRound_def (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_t : Finset (Fin m)) (st : AdaptiveState d)
    (g : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    globalFedAdaptiveRound η_l η_g β₁ β₂ K h_t S_t st g =
      adaptiveUpdate β₁ β₂ η_g h_t st
        (serverAverage S_t fun i ↦ localSGDOffset η_l K st.x (g i)) := rfl

/-- Multi-round rollout of Algorithm 1 (`\label{global}`, `src/method.tex:11-27`). -/
def globalFedAdaptiveRollout (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_seq : ℕ → Finset (Fin m)) (init : AdaptiveState d)
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → AdaptiveState d
  | 0 => init
  | t + 1 =>
    globalFedAdaptiveRound η_l η_g β₁ β₂ K (h t) (S_seq t)
      (globalFedAdaptiveRollout η_l η_g β₁ β₂ K h S_seq init g t) (g t)

@[simp, grind =]
theorem globalFedAdaptiveRollout_zero (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_seq : ℕ → Finset (Fin m)) (init : AdaptiveState d)
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    globalFedAdaptiveRollout η_l η_g β₁ β₂ K h S_seq init g 0 = init := rfl

@[simp, grind =]
theorem globalFedAdaptiveRollout_succ (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_seq : ℕ → Finset (Fin m)) (init : AdaptiveState d)
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    globalFedAdaptiveRollout η_l η_g β₁ β₂ K h S_seq init g (t + 1) =
      globalFedAdaptiveRound η_l η_g β₁ β₂ K (h t) (S_seq t)
        (globalFedAdaptiveRollout η_l η_g β₁ β₂ K h S_seq init g t) (g t) := rfl

end GlobalFederatedAdaptive

/-! ### Algorithm 2: Local Federated Adaptive (`\label{local}`, `src/method.tex:42-67`) -/

section LocalFederatedAdaptive

variable {m d : ℕ}

/-- One local adaptive step on client `i` in Algorithm 2 (`\label{local}`,
`src/method.tex:54-58`). -/
def localAdaptiveStep (η_l β₁ β₂ : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_i_τ : EuclideanSpace ℝ (Fin d)) : AdaptiveState d :=
  adaptiveUpdate β₁ β₂ η_l h_t st g_i_τ

/-- Definitional unfolding of `localAdaptiveStep`. -/
theorem localAdaptiveStep_def (η_l β₁ β₂ : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (st : AdaptiveState d) (g_i_τ : EuclideanSpace ℝ (Fin d)) :
    localAdaptiveStep η_l β₁ β₂ h_t st g_i_τ = adaptiveUpdate β₁ β₂ η_l h_t st g_i_τ := rfl

/-- Local `K`-step adaptive rollout on client `i` in Algorithm 2 (`\label{local}`,
`src/method.tex:52-59`). -/
def localAdaptiveRollout (η_l β₁ β₂ : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (init : AdaptiveState d) (g_i : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → AdaptiveState d
  | 0 => init
  | τ + 1 =>
    localAdaptiveStep η_l β₁ β₂ h_t
      (localAdaptiveRollout η_l β₁ β₂ h_t init g_i τ) (g_i τ)

@[simp, grind =]
theorem localAdaptiveRollout_zero (η_l β₁ β₂ : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (init : AdaptiveState d) (g_i : ℕ → EuclideanSpace ℝ (Fin d)) :
    localAdaptiveRollout η_l β₁ β₂ h_t init g_i 0 = init := rfl

@[simp, grind =]
theorem localAdaptiveRollout_succ (η_l β₁ β₂ : ℝ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (init : AdaptiveState d) (g_i : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ) :
    localAdaptiveRollout η_l β₁ β₂ h_t init g_i (τ + 1) =
      localAdaptiveStep η_l β₁ β₂ h_t
        (localAdaptiveRollout η_l β₁ β₂ h_t init g_i τ) (g_i τ) := rfl

/-- Local parameter offset communicated to the server in Algorithm 2 (`src/method.tex:60`):
`ĝ_i^t = x_{i,0}^t - x_{i,K}^t`. -/
def localAdaptiveOffset (η_l β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (init : AdaptiveState d) (g_i : ℕ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  init.x - (localAdaptiveRollout η_l β₁ β₂ h_t init g_i K).x

/-- Definitional unfolding of `localAdaptiveOffset`. -/
theorem localAdaptiveOffset_def (η_l β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (init : AdaptiveState d) (g_i : ℕ → EuclideanSpace ℝ (Fin d)) :
    localAdaptiveOffset η_l β₁ β₂ K h_t init g_i =
      init.x - (localAdaptiveRollout η_l β₁ β₂ h_t init g_i K).x := rfl

/-- Telescoped expansion of `localAdaptiveOffset` as the sum of local adaptive steps:
`x_{i,0}^t - x_{i,K}^t = η_l • ∑_{τ=0}^{K-1} m_{i,τ+1}^t / √v̂_{i,τ+1}^t`. -/
theorem localAdaptiveOffset_eq_smul_sum (η_l β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (init : AdaptiveState d) (g_i : ℕ → EuclideanSpace ℝ (Fin d)) :
    localAdaptiveOffset η_l β₁ β₂ K h_t init g_i =
      η_l • ∑ τ ∈ Finset.range K,
        vecDiv (localAdaptiveRollout η_l β₁ β₂ h_t init g_i (τ + 1)).m
          (vecSqrt (localAdaptiveRollout η_l β₁ β₂ h_t init g_i (τ + 1)).vHat) := by
  rw [localAdaptiveOffset_def]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, smul_add, ← ih, localAdaptiveRollout_succ,
      localAdaptiveStep_def, adaptiveUpdate_x]
    abel

/-- One communication round of Algorithm 2 (Local Federated Adaptive,
`src/method.tex:49-64`). -/
def localFedAdaptiveRound (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_t : Finset (Fin m)) (x_t : EuclideanSpace ℝ (Fin d))
    (clientInit : Fin m → EuclideanSpace ℝ (Fin d) → AdaptiveState d)
    (g : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let gHat_t := serverAverage S_t fun i ↦
    localAdaptiveOffset η_l β₁ β₂ K h_t (clientInit i x_t) (g i)
  x_t - η_g • gHat_t

/-- Definitional unfolding of `localFedAdaptiveRound`. -/
theorem localFedAdaptiveRound_def (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h_t : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_t : Finset (Fin m)) (x_t : EuclideanSpace ℝ (Fin d))
    (clientInit : Fin m → EuclideanSpace ℝ (Fin d) → AdaptiveState d)
    (g : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    localFedAdaptiveRound η_l η_g β₁ β₂ K h_t S_t x_t clientInit g =
      x_t - η_g • serverAverage S_t
        (fun i ↦ localAdaptiveOffset η_l β₁ β₂ K h_t (clientInit i x_t) (g i)) := rfl

/-- Multi-round rollout of Algorithm 2 (`\label{local}`, `src/method.tex:49-65`). -/
def localFedAdaptiveRollout (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (clientInit : ℕ → Fin m → EuclideanSpace ℝ (Fin d) → AdaptiveState d)
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    localFedAdaptiveRound η_l η_g β₁ β₂ K (h t) (S_seq t)
      (localFedAdaptiveRollout η_l η_g β₁ β₂ K h S_seq x₀ clientInit g t)
      (clientInit t) (g t)

@[simp, grind =]
theorem localFedAdaptiveRollout_zero (η_l η_g β₁ β₂ : ℝ) (K : ℕ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (clientInit : ℕ → Fin m → EuclideanSpace ℝ (Fin d) → AdaptiveState d)
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    localFedAdaptiveRollout η_l η_g β₁ β₂ K h S_seq x₀ clientInit g 0 = x₀ := rfl

end LocalFederatedAdaptive

/-! ### Algorithm 3: FedLADA (`\label{algorithm_fedLada}`, `src/method.tex:106-148`) -/

section FedLADA

variable {m d : ℕ}

/-- Local state initialization at the start of round `t` (`src/method.tex:119`):
`x_{i,0}^t = x^t`, `m_{i,0}^t = 0`, `v_{i,0}^t = v^t`, `v̂_{i,0}^t = v^t`. -/
def fedLADALocalInit (x_t v_t : EuclideanSpace ℝ (Fin d)) : FedLADALocalState d :=
  ⟨x_t, 0, v_t, v_t⟩

/-- Definitional unfolding of `fedLADALocalInit`. -/
theorem fedLADALocalInit_def (x_t v_t : EuclideanSpace ℝ (Fin d)) :
    fedLADALocalInit x_t v_t = ⟨x_t, 0, v_t, v_t⟩ := rfl

@[simp, grind =]
theorem fedLADALocalInit_x (x_t v_t : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalInit x_t v_t).x = x_t := rfl

@[simp, grind =]
theorem fedLADALocalInit_m (x_t v_t : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalInit x_t v_t).m = 0 := rfl

@[simp, grind =]
theorem fedLADALocalInit_v (x_t v_t : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalInit x_t v_t).v = v_t := rfl

@[simp, grind =]
theorem fedLADALocalInit_vHat (x_t v_t : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalInit x_t v_t).vHat = v_t := rfl

@[simp, grind =]
theorem fedLADALocalInit_vartheta (x_t v_t : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalInit x_t v_t).vartheta = invSqrt v_t := rfl

/-- Single local iteration step of FedLADA (`\label{algorithm_fedLada}`, `src/method.tex:122-126`):
- `m_{i,τ}^t = β₁ • m_{i,τ-1}^t + (1 - β₁) • g_{i,τ}^t`
- `v_{i,τ}^t = β₂ • v_{i,τ-1}^t + (1 - β₂) • (g_{i,τ}^t ⊙ g_{i,τ}^t)`
- `v̂_{i,τ}^t = max(v_{i,τ}^t, v̂_{i,τ-1}^t)`
- `ϑ_{i,τ}^t = 1 / √v̂_{i,τ}^t`
- `x_{i,τ}^t = x_{i,τ-1}^t - η_l • (α • (m_{i,τ}^t ⊙ ϑ_{i,τ}^t) + (1 - α) • g_a^t)`. -/
def fedLADALocalStep (cfg : FedLADAParams) (g_a_t : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) (g_τ : EuclideanSpace ℝ (Fin d)) : FedLADALocalState d :=
  let mNext := cfg.β₁ • st.m + (1 - cfg.β₁) • g_τ
  let vNext := cfg.β₂ • st.v + (1 - cfg.β₂) • vecSq g_τ
  let vHatNext := vecMax vNext st.vHat
  let varthetaNext := invSqrt vHatNext
  let xNext := st.x - cfg.η_l • (cfg.α • hadamard mNext varthetaNext + (1 - cfg.α) • g_a_t)
  ⟨xNext, mNext, vNext, vHatNext⟩

/-- Definitional unfolding of `fedLADALocalStep`. -/
theorem fedLADALocalStep_def (cfg : FedLADAParams) (g_a_t : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) (g_τ : EuclideanSpace ℝ (Fin d)) :
    fedLADALocalStep cfg g_a_t st g_τ =
      let mNext := cfg.β₁ • st.m + (1 - cfg.β₁) • g_τ
      let vNext := cfg.β₂ • st.v + (1 - cfg.β₂) • vecSq g_τ
      let vHatNext := vecMax vNext st.vHat
      let varthetaNext := invSqrt vHatNext
      ⟨st.x - cfg.η_l • (cfg.α • hadamard mNext varthetaNext + (1 - cfg.α) • g_a_t),
        mNext, vNext, vHatNext⟩ := rfl

@[simp, grind =]
theorem fedLADALocalStep_m (cfg : FedLADAParams) (g_a_t : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) (g_τ : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalStep cfg g_a_t st g_τ).m = cfg.β₁ • st.m + (1 - cfg.β₁) • g_τ := rfl

@[simp, grind =]
theorem fedLADALocalStep_v (cfg : FedLADAParams) (g_a_t : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) (g_τ : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalStep cfg g_a_t st g_τ).v = cfg.β₂ • st.v + (1 - cfg.β₂) • vecSq g_τ := rfl

@[simp, grind =]
theorem fedLADALocalStep_vHat (cfg : FedLADAParams) (g_a_t : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) (g_τ : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalStep cfg g_a_t st g_τ).vHat =
      vecMax (cfg.β₂ • st.v + (1 - cfg.β₂) • vecSq g_τ) st.vHat := rfl

@[simp, grind =]
theorem fedLADALocalStep_x (cfg : FedLADAParams) (g_a_t : EuclideanSpace ℝ (Fin d))
    (st : FedLADALocalState d) (g_τ : EuclideanSpace ℝ (Fin d)) :
    (fedLADALocalStep cfg g_a_t st g_τ).x =
      st.x - cfg.η_l •
        (cfg.α • hadamard (fedLADALocalStep cfg g_a_t st g_τ).m
          (fedLADALocalStep cfg g_a_t st g_τ).vartheta + (1 - cfg.α) • g_a_t) := rfl

/-- Local iteration rollout `(x_{i,τ}^t, m_{i,τ}^t, v_{i,τ}^t, v̂_{i,τ}^t)` for `τ ≥ 0`, where
step `τ + 1` consumes the `(τ + 1)`-th stochastic gradient `g_i (τ + 1)`
(`src/method.tex:119-127`, `src/appendix.tex:199, 209`). -/
def fedLADALocalRollout (cfg : FedLADAParams) (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → FedLADALocalState d
  | 0 => fedLADALocalInit x_t v_t
  | τ + 1 =>
    fedLADALocalStep cfg g_a_t (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ) (g_i (τ + 1))

@[simp, grind =]
theorem fedLADALocalRollout_zero (cfg : FedLADAParams) (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) :
    fedLADALocalRollout cfg x_t v_t g_a_t g_i 0 = fedLADALocalInit x_t v_t := rfl

@[simp, grind =]
theorem fedLADALocalRollout_succ (cfg : FedLADAParams) (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ) :
    fedLADALocalRollout cfg x_t v_t g_a_t g_i (τ + 1) =
      fedLADALocalStep cfg g_a_t (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ) (g_i (τ + 1)) := rfl

/-- Closed-form exponential moving-average formula for the local momentum `m_{i,k}^t`
(`src/convergence_analysis.tex:21`):
`m_{i,k}^t = (1 - β₁) • ∑_{τ=1}^k β₁^{k - τ} • g_{i,τ}^t`. -/
theorem fedLADALocalRollout_m_eq_sum (cfg : FedLADAParams)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (fedLADALocalRollout cfg x_t v_t g_a_t g_i k).m =
      (1 - cfg.β₁) • ∑ τ ∈ Finset.Icc 1 k, cfg.β₁ ^ (k - τ) • g_i τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fedLADALocalRollout_succ, fedLADALocalStep_m, ih,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.sub_self, pow_zero, one_smul,
      smul_add, smul_comm cfg.β₁ (1 - cfg.β₁), Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτle : τ ≤ k := (Finset.mem_Icc.mp hτ).2
    have hsub : k + 1 - τ = (k - τ) + 1 := Nat.succ_sub hτle
    rw [hsub, pow_succ', smul_smul]

/-- Coordinatewise `ℓ_∞` bound on local momentum (`src/convergence_analysis.tex:21`):
if `0 ≤ β₁ ≤ 1` and `‖g_{i,τ}^t‖_∞ ≤ G_g` for all `1 ≤ τ ≤ k`, then
`‖m_{i,k}^t‖_∞ ≤ (1 - β₁^k) * G_g ≤ G_g`. -/
theorem linfNorm_fedLADALocalRollout_m_le (cfg : FedLADAParams)
    (hβ0 : 0 ≤ cfg.β₁) (hβ1 : cfg.β₁ ≤ 1)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) {G_g : ℝ} (hG : 0 ≤ G_g) (k : ℕ)
    (hg : ∀ τ ∈ Finset.Icc 1 k, linfNorm (g_i τ) ≤ G_g) :
    linfNorm (fedLADALocalRollout cfg x_t v_t g_a_t g_i k).m ≤ (1 - cfg.β₁ ^ k) * G_g ∧
      linfNorm (fedLADALocalRollout cfg x_t v_t g_a_t g_i k).m ≤ G_g := by
  have h1 : linfNorm (fedLADALocalRollout cfg x_t v_t g_a_t g_i k).m ≤ (1 - cfg.β₁ ^ k) * G_g := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [fedLADALocalRollout_succ, fedLADALocalStep_m]
      have hm_prev : linfNorm (fedLADALocalRollout cfg x_t v_t g_a_t g_i m).m ≤
          (1 - cfg.β₁ ^ m) * G_g :=
        ih fun τ hτ ↦ hg τ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
          (Finset.mem_Icc.mp hτ).2.trans (Nat.le_succ m)⟩)
      have hg_curr : linfNorm (g_i (m + 1)) ≤ G_g :=
        hg (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, le_rfl⟩)
      calc
        linfNorm (cfg.β₁ • (fedLADALocalRollout cfg x_t v_t g_a_t g_i m).m +
            (1 - cfg.β₁) • g_i (m + 1))
          ≤ linfNorm (cfg.β₁ • (fedLADALocalRollout cfg x_t v_t g_a_t g_i m).m) +
              linfNorm ((1 - cfg.β₁) • g_i (m + 1)) :=
            linfNorm_add_le _ _
        _ = cfg.β₁ * linfNorm (fedLADALocalRollout cfg x_t v_t g_a_t g_i m).m +
              (1 - cfg.β₁) * linfNorm (g_i (m + 1)) := by
            rw [linfNorm_smul, linfNorm_smul, abs_of_nonneg hβ0,
              abs_of_nonneg (sub_nonneg.mpr hβ1)]
        _ ≤ cfg.β₁ * ((1 - cfg.β₁ ^ m) * G_g) + (1 - cfg.β₁) * G_g :=
            add_le_add (mul_le_mul_of_nonneg_left hm_prev hβ0)
              (mul_le_mul_of_nonneg_left hg_curr (sub_nonneg.mpr hβ1))
        _ = (1 - cfg.β₁ ^ (m + 1)) * G_g := by
            rw [pow_succ']; ring
  refine ⟨h1, h1.trans ?_⟩
  have hpow : 0 ≤ cfg.β₁ ^ k := pow_nonneg hβ0 k
  nlinarith

/-- Telescoped local parameter offset after `k` local steps (`src/appendix.tex:209`):
`x_{i,0}^t - x_{i,k}^t = ∑_{τ=1}^k η_l • (α • (m_{i,τ}^t ⊙ ϑ_{i,τ}^t) + (1 - α) • g_a^t)`. -/
theorem fedLADALocalRollout_offset_eq_sum (cfg : FedLADAParams)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    x_t - (fedLADALocalRollout cfg x_t v_t g_a_t g_i k).x =
      ∑ τ ∈ Finset.Icc 1 k,
        cfg.η_l •
          (cfg.α • hadamard (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).m
            (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).vartheta + (1 - cfg.α) • g_a_t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ← ih,
      fedLADALocalRollout_succ, fedLADALocalStep_x]
    abel

/-- Initial global server state at `t = 0` (`src/method.tex:111`):
`x^0 = x_0`, `v^0 = v̂^0 = ε_v^2`, `g_a^0 = 0`, and `x^{-1} = x_0`. -/
def fedLADAGlobalInit (cfg : FedLADAParams) (x₀ : EuclideanSpace ℝ (Fin d)) :
    FedLADAGlobalState d :=
  ⟨x₀, constVec d (cfg.ε_v ^ 2), 0, x₀⟩

/-- Definitional unfolding of `fedLADAGlobalInit`. -/
theorem fedLADAGlobalInit_def (cfg : FedLADAParams) (x₀ : EuclideanSpace ℝ (Fin d)) :
    fedLADAGlobalInit cfg x₀ = ⟨x₀, constVec d (cfg.ε_v ^ 2), 0, x₀⟩ := rfl

@[simp, grind =]
theorem fedLADAGlobalInit_x (cfg : FedLADAParams) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fedLADAGlobalInit cfg x₀).x = x₀ := rfl

@[simp, grind =]
theorem fedLADAGlobalInit_v (cfg : FedLADAParams) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fedLADAGlobalInit cfg x₀).v = constVec d (cfg.ε_v ^ 2) := rfl

@[simp, grind =]
theorem fedLADAGlobalInit_g_a (cfg : FedLADAParams) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fedLADAGlobalInit cfg x₀).g_a = 0 := rfl

@[simp, grind =]
theorem fedLADAGlobalInit_xPrev (cfg : FedLADAParams) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fedLADAGlobalInit cfg x₀).xPrev = x₀ := rfl

/-- At `t = 0`, `z^0 = x^0` whenever `α ≠ 0`. -/
theorem fedLADAGlobalInit_z {cfg : FedLADAParams} (hα : cfg.α ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fedLADAGlobalInit cfg x₀).z cfg = x₀ := by
  rw [FedLADAGlobalState.z_def, fedLADAGlobalInit_x, fedLADAGlobalInit_xPrev, ← sub_smul]
  have h1 : 1 / cfg.α - (1 - cfg.α) / cfg.α = 1 := by field_simp [hα]; ring
  rw [h1, one_smul]

/-- One communication round of Algorithm 3 (FedLADA,
`src/method.tex:116-133`):
- Each client `i` runs `K` local steps from `(x^t, 0, v^t, v^t)` with global offset `g_a^t`.
- The server aggregates over the sampled active set `S_t` (`|S_t| = S`):
  `v^{t+1} = (1 / |S_t|) • ∑_{i ∈ S_t} v̂_{i,K}^t`,
  `x^{t+1} = x^t - η_g • (1 / |S_t|) • ∑_{i ∈ S_t} (x_{i,0}^t - x_{i,K}^t)`,
  `g_a^{t+1} = (1 / (η_g * η_l * K)) • (x^t - x^{t+1})`. -/
def fedLADARoundStep (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : FedLADAGlobalState d :=
  let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ
  let vNext := serverAverage S_t fun i ↦ (loc i cfg.K).vHat
  let avgOffset := serverAverage S_t fun i ↦ st.x - (loc i cfg.K).x
  let xNext := st.x - cfg.η_g • avgOffset
  let gaNext := (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ))) • (st.x - xNext)
  ⟨xNext, vNext, gaNext, st.x⟩

/-- Definitional unfolding of `fedLADARoundStep`. -/
theorem fedLADARoundStep_def (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    fedLADARoundStep cfg S_t st g_t =
      let loc := fun i τ ↦ fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ
      let vNext := serverAverage S_t fun i ↦ (loc i cfg.K).vHat
      let avgOffset := serverAverage S_t fun i ↦ st.x - (loc i cfg.K).x
      let xNext := st.x - cfg.η_g • avgOffset
      let gaNext := (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ))) • (st.x - xNext)
      ⟨xNext, vNext, gaNext, st.x⟩ := rfl

@[simp, grind =]
theorem fedLADARoundStep_xPrev (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARoundStep cfg S_t st g_t).xPrev = st.x := rfl

@[simp, grind =]
theorem fedLADARoundStep_v (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARoundStep cfg S_t st g_t).v =
      serverAverage S_t fun i ↦
        (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) cfg.K).vHat := rfl

@[simp, grind =]
theorem fedLADARoundStep_x (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARoundStep cfg S_t st g_t).x =
      st.x - cfg.η_g • serverAverage S_t
        (fun i ↦ st.x - (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) cfg.K).x) := rfl

@[simp, grind =]
theorem fedLADARoundStep_g_a (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARoundStep cfg S_t st g_t).g_a =
      (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ))) •
        (st.x - (fedLADARoundStep cfg S_t st g_t).x) := rfl

/-- Multi-round rollout of Algorithm 3 (FedLADA,
`src/method.tex:113-134`). -/
def fedLADARollout (cfg : FedLADAParams) (S_seq : ℕ → Finset (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → FedLADAGlobalState d
  | 0 => fedLADAGlobalInit cfg x₀
  | t + 1 => fedLADARoundStep cfg (S_seq t) (fedLADARollout cfg S_seq x₀ g t) (g t)

@[simp, grind =]
theorem fedLADARollout_zero (cfg : FedLADAParams) (S_seq : ℕ → Finset (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    fedLADARollout cfg S_seq x₀ g 0 = fedLADAGlobalInit cfg x₀ := rfl

@[simp, grind =]
theorem fedLADARollout_succ (cfg : FedLADAParams) (S_seq : ℕ → Finset (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    fedLADARollout cfg S_seq x₀ g (t + 1) =
      fedLADARoundStep cfg (S_seq t) (fedLADARollout cfg S_seq x₀ g t) (g t) := rfl

/-- Average adaptive direction across active clients `i ∈ S_t` and local iterations
`τ ∈ {1, ..., K}` at round `t`:
`(1 / (|S_t| * K)) • ∑_{i ∈ S_t} ∑_{τ=1}^K m_{i,τ}^t ⊙ ϑ_{i,τ}^t`. -/
def roundAdaptiveDirection (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
    ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
      hadamard (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m
        (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).vartheta

/-- Definitional unfolding of `roundAdaptiveDirection`. -/
theorem roundAdaptiveDirection_def (cfg : FedLADAParams) (S_t : Finset (Fin m))
    (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    roundAdaptiveDirection cfg S_t st g_t =
      (1 / ((S_t.card : ℝ) * (cfg.K : ℝ))) •
        ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          hadamard (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m
            (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).vartheta := rfl

private lemma sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- Exact expansion of the global parameter difference `x^t - x^{t+1}` (`src/appendix.tex:209`):
for `S_t.Nonempty`,
`x^t - x^{t+1} = (η_g * η_l * K) • (α • roundAdaptiveDirection + (1 - α) • g_a^t)`. -/
theorem fedLADARoundStep_x_sub_eq (cfg : FedLADAParams) {S_t : Finset (Fin m)}
    (hS : S_t.Nonempty) (st : FedLADAGlobalState d)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    st.x - (fedLADARoundStep cfg S_t st g_t).x =
      (cfg.η_g * cfg.η_l * (cfg.K : ℝ)) •
        (cfg.α • roundAdaptiveDirection cfg S_t st g_t + (1 - cfg.α) • st.g_a) := by
  have hS_pos : (0 : ℝ) < S_t.card := Nat.cast_pos.mpr hS.card_pos
  have hS_ne : (S_t.card : ℝ) ≠ 0 := hS_pos.ne'
  rw [fedLADARoundStep_x, sub_sub_cancel, serverAverage_def, roundAdaptiveDirection_def]
  have hsum :
      (∑ i ∈ S_t, (st.x - (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) cfg.K).x)) =
        ∑ i ∈ S_t, ∑ τ ∈ Finset.Icc 1 cfg.K,
          cfg.η_l •
            (cfg.α • hadamard (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).m
              (fedLADALocalRollout cfg st.x st.v st.g_a (g_t i) τ).vartheta +
              (1 - cfg.α) • st.g_a) :=
    Finset.sum_congr rfl fun i _ ↦
      fedLADALocalRollout_offset_eq_sum cfg st.x st.v st.g_a (g_t i) cfg.K
  rw [hsum]
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sum_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rcases eq_or_ne cfg.K 0 with hK0 | hKne
  · simp [hK0]
  · have hK_ne : (cfg.K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKne
    field_simp [hS_ne, hK_ne]

/-- **Exponential Moving-Average Identity for `g_a^{t+1}`**
(`src/method.tex:146`, Eq. (4); `src/appendix.tex:501`):
When `η_g ≠ 0`, `η_l ≠ 0`, `K ≠ 0`, and `S_t.Nonempty`,
`g_a^{t+1} = α • ((1 / (|S_t| * K)) • ∑_{i ∈ S_t} ∑_{τ=1}^K m_{i,τ}^t ⊙ ϑ_{i,τ}^t) +
  (1 - α) • g_a^t`. -/
theorem fedLADARoundStep_g_a_eq (cfg : FedLADAParams)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty)
    (st : FedLADAGlobalState d) (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARoundStep cfg S_t st g_t).g_a =
      cfg.α • roundAdaptiveDirection cfg S_t st g_t + (1 - cfg.α) • st.g_a := by
  have hprod_ne : cfg.η_g * cfg.η_l * (cfg.K : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hηg hηl) (Nat.cast_ne_zero.mpr hK)
  rw [fedLADARoundStep_g_a, fedLADARoundStep_x_sub_eq cfg hS st g_t,
    smul_smul, one_div_mul_cancel hprod_ne, one_smul]

/-- Squared Euclidean norm inequality for `g_a^{t+1}` (`src/appendix.tex:502`):
for `0 ≤ α ≤ 1`, `η_g ≠ 0`, `η_l ≠ 0`, `K ≠ 0`, and `S_t.Nonempty`,
`‖g_a^{t+1}‖^2 ≤ α * ‖roundAdaptiveDirection‖^2 + (1 - α) * ‖g_a^t‖^2`. -/
theorem norm_fedLADARoundStep_g_a_sq_le (cfg : FedLADAParams)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0)
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty)
    (st : FedLADAGlobalState d) (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    ‖(fedLADARoundStep cfg S_t st g_t).g_a‖ ^ 2 ≤
      cfg.α * ‖roundAdaptiveDirection cfg S_t st g_t‖ ^ 2 + (1 - cfg.α) * ‖st.g_a‖ ^ 2 := by
  rw [fedLADARoundStep_g_a_eq cfg hηg hηl hK hS st g_t]
  exact norm_convex_comb_sq_le hα0 hα1

/-- Global step relation `x^t - x^{t-1} = -(η_g * η_l * K) • g_a^t = -(η * η_l) • g_a^t`
along a FedLADA rollout (`src/appendix.tex:208-209`). -/
theorem fedLADARollout_x_sub_xPrev (cfg : FedLADAParams)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0)
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (fedLADARollout cfg S_seq x₀ g t).x - (fedLADARollout cfg S_seq x₀ g t).xPrev =
      -(cfg.effLR * cfg.η_l) • (fedLADARollout cfg S_seq x₀ g t).g_a := by
  cases t with
  | zero => simp
  | succ t =>
    have hprod_ne : cfg.η_g * cfg.η_l * (cfg.K : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hηg hηl) (Nat.cast_ne_zero.mpr hK)
    rw [fedLADARollout_succ, fedLADARoundStep_xPrev, fedLADARoundStep_g_a,
      smul_smul, FedLADAParams.effLR_def]
    have h1 :
        -((cfg.K : ℝ) * cfg.η_g * cfg.η_l) * (1 / (cfg.η_g * cfg.η_l * (cfg.K : ℝ))) = -1 := by
      field_simp [hprod_ne]
    rw [h1, neg_one_smul, neg_sub]

/-- Relation between `x^t` and `z^t` (`src/appendix.tex:354-356`):
`x^t - z^t = (((1 - α) / α) * η * η_l) • g_a^t` and
`‖x^t - z^t‖^2 = ((1 - α) / α)^2 * η^2 * η_l^2 * ‖g_a^t‖^2`. -/
theorem fedLADARollout_x_sub_z (cfg : FedLADAParams)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0) (hα : cfg.α ≠ 0)
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (fedLADARollout cfg S_seq x₀ g t).x - (fedLADARollout cfg S_seq x₀ g t).z cfg =
      (((1 - cfg.α) / cfg.α) * (cfg.effLR * cfg.η_l)) •
        (fedLADARollout cfg S_seq x₀ g t).g_a ∧
    ‖(fedLADARollout cfg S_seq x₀ g t).x - (fedLADARollout cfg S_seq x₀ g t).z cfg‖ ^ 2 =
      ((1 - cfg.α) / cfg.α) ^ 2 * cfg.effLR ^ 2 * cfg.η_l ^ 2 *
        ‖(fedLADARollout cfg S_seq x₀ g t).g_a‖ ^ 2 := by
  set st := fedLADARollout cfg S_seq x₀ g t
  have hdiff : st.x - st.z cfg = -((1 - cfg.α) / cfg.α) • (st.x - st.xPrev) := by
    rw [FedLADAGlobalState.z_def]
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hα]
    ring
  have hprev := fedLADARollout_x_sub_xPrev cfg hηg hηl hK S_seq x₀ g t
  have hvec : st.x - st.z cfg =
      (((1 - cfg.α) / cfg.α) * (cfg.effLR * cfg.η_l)) • st.g_a := by
    rw [hdiff, hprev, smul_smul]
    congr 1
    ring
  refine ⟨hvec, ?_⟩
  rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Lemma B.8 (`\label{lemma_update}`, `src/appendix.tex:197-214`)** (single-round form):
Whenever `st.x - st.xPrev = -(η * η_l) • st.g_a`, `α ≠ 0`, and `S_t.Nonempty`,
`z^{t+1} = z^t - (η * η_l) • ((1 / (|S_t| * K)) • ∑_{i ∈ S_t} ∑_{τ=1}^K m_{i,τ}^t ⊙ ϑ_{i,τ}^t)`. -/
theorem fedLADARoundStep_z_eq (cfg : FedLADAParams) (hα : cfg.α ≠ 0)
    {S_t : Finset (Fin m)} (hS : S_t.Nonempty) (st : FedLADAGlobalState d)
    (hprev : st.x - st.xPrev = -(cfg.effLR * cfg.η_l) • st.g_a)
    (g_t : Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARoundStep cfg S_t st g_t).z cfg =
      st.z cfg - (cfg.effLR * cfg.η_l) • roundAdaptiveDirection cfg S_t st g_t := by
  have hstep := fedLADARoundStep_x_sub_eq cfg hS st g_t
  have hxNext : (fedLADARoundStep cfg S_t st g_t).x =
      st.x - (cfg.effLR * cfg.η_l) •
        (cfg.α • roundAdaptiveDirection cfg S_t st g_t + (1 - cfg.α) • st.g_a) := by
    rw [sub_eq_iff_eq_add] at hstep
    rw [FedLADAParams.effLR_def]
    have hmul : (cfg.K : ℝ) * cfg.η_g * cfg.η_l = cfg.η_g * cfg.η_l * (cfg.K : ℝ) := by ring
    rw [hmul, hstep, add_sub_cancel_left]
  have hxPrev : st.xPrev = st.x + (cfg.effLR * cfg.η_l) • st.g_a := by
    ext j
    have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hprev
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
    linarith
  rw [FedLADAGlobalState.z_def, FedLADAGlobalState.z_def, fedLADARoundStep_xPrev, hxNext, hxPrev]
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hα]
  ring

/-- **Lemma B.8 (`\label{lemma_update}`, `src/appendix.tex:197-214`)** (rollout form):
Along any FedLADA rollout with `η_g ≠ 0`, `η_l ≠ 0`, `K ≠ 0`, `α ≠ 0`, and `(S_seq t).Nonempty`,
`z^{t+1} = z^t - (η * η_l) • roundAdaptiveDirection`. -/
theorem fedLADARollout_z_succ (cfg : FedLADAParams)
    (hηg : cfg.η_g ≠ 0) (hηl : cfg.η_l ≠ 0) (hK : cfg.K ≠ 0) (hα : cfg.α ≠ 0)
    (S_seq : ℕ → Finset (Fin m)) (t : ℕ) (hS : (S_seq t).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) :
    (fedLADARollout cfg S_seq x₀ g (t + 1)).z cfg =
      (fedLADARollout cfg S_seq x₀ g t).z cfg -
        (cfg.effLR * cfg.η_l) •
          roundAdaptiveDirection cfg (S_seq t) (fedLADARollout cfg S_seq x₀ g t) (g t) := by
  rw [fedLADARollout_succ]
  exact fedLADARoundStep_z_eq cfg hα hS (fedLADARollout cfg S_seq x₀ g t)
    (fedLADARollout_x_sub_xPrev cfg hηg hηl hK S_seq x₀ g t) (g t)

/-! ### Monotonicity and bounds of `v̂_{i,τ}^t` and `ϑ_{i,τ}^t`
(`src/convergence_analysis.tex:23-35`) -/

/-- Coordinatewise monotonicity of `v̂_{i,τ}^t` along local iterations
(`src/convergence_analysis.tex:23-25`): for `τ₁ ≤ τ₂`, `(v̂_{i,τ₁}^t)_j ≤ (v̂_{i,τ₂}^t)_j`. -/
theorem fedLADALocalRollout_vHat_mono (cfg : FedLADAParams)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) (j : Fin d) :
    (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ₁).vHat j ≤
      (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ₂).vHat j := by
  induction hτ with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact ih.trans (le_vecMax_right _ _ j)

/-- Coordinatewise lower bound on `v_{i,τ}^t` and `v̂_{i,τ}^t` from the round initialization:
if `0 ≤ β₂ ≤ 1` and `c ≤ (v_t)_j`, then `c ≤ (v̂_{i,τ}^t)_j` for all `τ`. -/
theorem fedLADALocalRollout_vHat_ge_of_init (cfg : FedLADAParams)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) (c : ℝ) {j : Fin d} (hv : c ≤ v_t j) (τ : ℕ) :
    c ≤ (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).vHat j :=
  hv.trans (fedLADALocalRollout_vHat_mono cfg x_t v_t g_a_t g_i (Nat.zero_le τ) j)

/-- Coordinatewise antitone property of `ϑ_{i,τ}^t = 1 / √v̂_{i,τ}^t` (`src/appendix.tex:388`):
if `0 < (v_t)_j` and `τ₁ ≤ τ₂`, then `(ϑ_{i,τ₂}^t)_j ≤ (ϑ_{i,τ₁}^t)_j`. -/
theorem fedLADALocalRollout_vartheta_antitone (cfg : FedLADAParams)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) {j : Fin d} (hv : 0 < v_t j)
    {τ₁ τ₂ : ℕ} (hτ : τ₁ ≤ τ₂) :
    (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ₂).vartheta j ≤
      (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ₁).vartheta j := by
  have hv1 : 0 < (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ₁).vHat j :=
    hv.trans_le (fedLADALocalRollout_vHat_ge_of_init cfg x_t v_t g_a_t g_i _ le_rfl τ₁)
  have hmono := fedLADALocalRollout_vHat_mono cfg x_t v_t g_a_t g_i hτ j
  simp only [FedLADALocalState.vartheta_apply]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv1) (Real.sqrt_le_sqrt hmono)

/-- Coordinatewise upper bound on `v_{i,τ}^t` and `v̂_{i,τ}^t`:
if `0 ≤ β₂ ≤ 1`, `(v_t)_j ≤ M`, and `(g_{i,s}^t)_j^2 ≤ M` for all `1 ≤ s ≤ τ`, then
`(v_{i,τ}^t)_j ≤ M` and `(v̂_{i,τ}^t)_j ≤ M`. -/
theorem fedLADALocalRollout_vHat_le_of_init (cfg : FedLADAParams)
    (hβ0 : 0 ≤ cfg.β₂) (hβ1 : cfg.β₂ ≤ 1)
    (x_t v_t g_a_t : EuclideanSpace ℝ (Fin d))
    (g_i : ℕ → EuclideanSpace ℝ (Fin d)) {M : ℝ} {j : Fin d} (hv : v_t j ≤ M)
    (τ : ℕ) (hg : ∀ s ∈ Finset.Icc 1 τ, (g_i s j) ^ 2 ≤ M) :
    (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).v j ≤ M ∧
      (fedLADALocalRollout cfg x_t v_t g_a_t g_i τ).vHat j ≤ M := by
  induction τ with
  | zero => exact ⟨hv, hv⟩
  | succ k ih =>
    have hk := ih fun s hs ↦ hg s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ k)⟩)
    have hgk : (g_i (k + 1) j) ^ 2 ≤ M :=
      hg (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩)
    have hv_next : (fedLADALocalRollout cfg x_t v_t g_a_t g_i (k + 1)).v j ≤ M := by
      simp only [fedLADALocalRollout_succ, fedLADALocalStep_v, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vecSq_apply, ← sq]
      calc
        cfg.β₂ * (fedLADALocalRollout cfg x_t v_t g_a_t g_i k).v j +
            (1 - cfg.β₂) * (g_i (k + 1) j) ^ 2
          ≤ cfg.β₂ * M + (1 - cfg.β₂) * M :=
            add_le_add (mul_le_mul_of_nonneg_left hk.1 hβ0)
              (mul_le_mul_of_nonneg_left hgk (sub_nonneg.mpr hβ1))
        _ = M := by ring
    refine ⟨hv_next, ?_⟩
    simp only [fedLADALocalRollout_succ, fedLADALocalStep_vHat, vecMax_apply]
    exact max_le hv_next hk.2

/-- Global second-order momentum floor invariant (`src/convergence_analysis.tex:35`,
`src/appendix.tex:284`):
if `0 < ε_v` and every round uses a nonempty active client subset `(S_seq t).Nonempty`, then
`ε_v^2 ≤ (v^t)_j` for all `t` and `j`. -/
theorem fedLADARollout_v_ge_eps_sq (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m)) (hS : ∀ t, (S_seq t).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin d) :
    cfg.ε_v ^ 2 ≤ (fedLADARollout cfg S_seq x₀ g t).v j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [fedLADARollout_succ, fedLADARoundStep_v, serverAverage_def]
    simp only [PiLp.smul_apply, sum_apply, smul_eq_mul]
    have hcard_pos : (0 : ℝ) < (S_seq t).card := Nat.cast_pos.mpr (hS t).card_pos
    calc
      cfg.ε_v ^ 2 = 1 / ((S_seq t).card : ℝ) * ∑ _i ∈ S_seq t, cfg.ε_v ^ 2 := by
        simp [inv_mul_cancel_left₀ hcard_pos.ne']
      _ ≤ 1 / ((S_seq t).card : ℝ) *
            ∑ i ∈ S_seq t,
              (fedLADALocalRollout cfg (fedLADARollout cfg S_seq x₀ g t).x
                (fedLADARollout cfg S_seq x₀ g t).v (fedLADARollout cfg S_seq x₀ g t).g_a
                (g t i) cfg.K).vHat j :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            fedLADALocalRollout_vHat_ge_of_init cfg _ _ _ _ _ ih cfg.K)
          (by positivity)

/-- Global second-order momentum ceiling invariant (`src/convergence_analysis.tex:35`):
if `0 ≤ β₂ ≤ 1`, `0 ≤ G_g`, `ε_v ≤ G_g`, and `‖g_{i,τ}^t‖_∞ ≤ G_g` for all `t, i, τ`, then
`(v^t)_j ≤ G_g^2` for all `t` and `j`. -/
theorem fedLADARollout_v_le_sq (cfg : FedLADAParams)
    (hβ0 : 0 ≤ cfg.β₂) (hβ1 : cfg.β₂ ≤ 1)
    {G_g : ℝ} (hε : 0 ≤ cfg.ε_v) (hεG : cfg.ε_v ≤ G_g)
    (S_seq : ℕ → Finset (Fin m)) (hS : ∀ t, (S_seq t).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d))
    (hg : ∀ t i τ, linfNorm (g t i τ) ≤ G_g) (t : ℕ) (j : Fin d) :
    (fedLADARollout cfg S_seq x₀ g t).v j ≤ G_g ^ 2 := by
  induction t with
  | zero =>
    simp only [fedLADARollout_zero, fedLADAGlobalInit_v, constVec_apply]
    exact pow_le_pow_left₀ hε hεG 2
  | succ t ih =>
    rw [fedLADARollout_succ, fedLADARoundStep_v, serverAverage_def]
    simp only [PiLp.smul_apply, sum_apply, smul_eq_mul]
    have hcard_pos : (0 : ℝ) < (S_seq t).card := Nat.cast_pos.mpr (hS t).card_pos
    calc
      1 / ((S_seq t).card : ℝ) *
          ∑ i ∈ S_seq t,
            (fedLADALocalRollout cfg (fedLADARollout cfg S_seq x₀ g t).x
              (fedLADARollout cfg S_seq x₀ g t).v (fedLADARollout cfg S_seq x₀ g t).g_a
              (g t i) cfg.K).vHat j
        ≤ 1 / ((S_seq t).card : ℝ) * ∑ _i ∈ S_seq t, G_g ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          exact (fedLADALocalRollout_vHat_le_of_init cfg hβ0 hβ1 _ _ _ _ ih cfg.K
            fun s _ ↦ (sq_apply_le_linfNorm_sq (g t i s) j).trans
              (pow_le_pow_left₀ (linfNorm_nonneg _) (hg t i s) 2)).2
      _ = G_g ^ 2 := by simp [inv_mul_cancel_left₀ hcard_pos.ne']

/-- Two-sided coordinatewise and `ℓ_∞` bounds on `ϑ_{i,τ}^t` (`src/convergence_analysis.tex:35`):
if `0 < ε_v ≤ G_g` and `ε_v^2 ≤ (v̂_{i,τ}^t)_j ≤ G_g^2` for all `j`, then
`1 / G_g ≤ (ϑ_{i,τ}^t)_j ≤ 1 / ε_v` and `‖ϑ_{i,τ}^t‖_∞ ≤ 1 / ε_v`. -/
theorem fedLADALocalRollout_vartheta_bounds {st : FedLADALocalState d}
    {ε_v G_g : ℝ} (hε : 0 < ε_v) (hεG : ε_v ≤ G_g)
    (hlow : ∀ j : Fin d, ε_v ^ 2 ≤ st.vHat j)
    (high : ∀ j : Fin d, st.vHat j ≤ G_g ^ 2) :
    (∀ j : Fin d, 1 / G_g ≤ st.vartheta j ∧ st.vartheta j ≤ 1 / ε_v) ∧
      linfNorm st.vartheta ≤ 1 / ε_v := by
  have hG_pos : 0 < G_g := hε.trans_le hεG
  have hcoord : ∀ j : Fin d, 1 / G_g ≤ st.vartheta j ∧ st.vartheta j ≤ 1 / ε_v := fun j ↦ by
    simp only [FedLADALocalState.vartheta_apply]
    have hsqrt_low : ε_v ≤ Real.sqrt (st.vHat j) := by
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt (hlow j)
    have hsqrt_high : Real.sqrt (st.vHat j) ≤ G_g := by
      rw [← Real.sqrt_sq hG_pos.le]
      exact Real.sqrt_le_sqrt (high j)
    exact ⟨one_div_le_one_div_of_le (hε.trans_le hsqrt_low) hsqrt_high,
      one_div_le_one_div_of_le hε hsqrt_low⟩
  refine ⟨hcoord, ?_⟩
  rw [linfNorm_le_iff (by positivity)]
  intro j
  have hpos : 0 ≤ st.vartheta j := invSqrt_apply_nonneg st.vHat j
  rw [abs_of_nonneg hpos]
  exact (hcoord j).2

/-- AMSGrad squared reciprocal-square-root difference bound (`src/appendix.tex:277-281`):
for `0 < ε_v` and `ε_v^2 ≤ v₀ ≤ v_τ`,
`(1 / √v_τ - 1 / √v₀)^2 ≤ (v_τ - v₀) / ε_v^4`. -/
theorem inv_sqrt_sub_sq_le_div_pow_four {ε_v v₀ v_τ : ℝ}
    (hε : 0 < ε_v) (hv₀ : ε_v ^ 2 ≤ v₀) (hmono : v₀ ≤ v_τ) :
    (1 / Real.sqrt v_τ - 1 / Real.sqrt v₀) ^ 2 ≤ (v_τ - v₀) / ε_v ^ 4 := by
  have hv₀_pos : 0 < v₀ := (sq_pos_of_pos hε).trans_le hv₀
  have hvτ_pos : 0 < v_τ := hv₀_pos.trans_le hmono
  have hsqrt₀_pos : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀_pos
  have hsqrtτ_pos : 0 < Real.sqrt v_τ := Real.sqrt_pos.mpr hvτ_pos
  have hsqrt_mono : Real.sqrt v₀ ≤ Real.sqrt v_τ := Real.sqrt_le_sqrt hmono
  have hident :
      (1 / Real.sqrt v_τ - 1 / Real.sqrt v₀) ^ 2 =
        (Real.sqrt v_τ - Real.sqrt v₀) ^ 2 / (v_τ * v₀) := by
    have h1 : 1 / Real.sqrt v_τ - 1 / Real.sqrt v₀ =
        (Real.sqrt v₀ - Real.sqrt v_τ) / (Real.sqrt v_τ * Real.sqrt v₀) := by
      field_simp [hsqrt₀_pos.ne', hsqrtτ_pos.ne']
    rw [h1, div_pow, mul_pow, Real.sq_sqrt hvτ_pos.le, Real.sq_sqrt hv₀_pos.le]
    ring
  rw [hident]
  have hnum : (Real.sqrt v_τ - Real.sqrt v₀) ^ 2 ≤ v_τ - v₀ := by
    have hsq₀ : Real.sqrt v₀ * Real.sqrt v₀ = v₀ := Real.mul_self_sqrt hv₀_pos.le
    have hsqτ : Real.sqrt v_τ * Real.sqrt v_τ = v_τ := Real.mul_self_sqrt hvτ_pos.le
    have hprod : Real.sqrt v₀ * Real.sqrt v₀ ≤ Real.sqrt v_τ * Real.sqrt v₀ :=
      mul_le_mul_of_nonneg_right hsqrt_mono hsqrt₀_pos.le
    nlinarith
  have hden : ε_v ^ 4 ≤ v_τ * v₀ := by
    have : ε_v ^ 4 = ε_v ^ 2 * ε_v ^ 2 := by ring
    rw [this]
    exact mul_le_mul (hv₀.trans hmono) hv₀ (by positivity) (by positivity)
  calc
    (Real.sqrt v_τ - Real.sqrt v₀) ^ 2 / (v_τ * v₀)
      ≤ (v_τ - v₀) / (v_τ * v₀) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (v_τ - v₀) / ε_v ^ 4 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hmono) (by positivity) hden

/-- AMSGrad absolute reciprocal-square-root difference bound (`src/appendix.tex:553-557`):
for `0 < ε_v` and `ε_v^2 ≤ v₀ ≤ v_τ`,
`|1 / √v_τ - 1 / √v₀| ≤ (v_τ - v₀) / (2 * ε_v^3)`. -/
theorem abs_inv_sqrt_sub_le_div_two_mul_pow_three {ε_v v₀ v_τ : ℝ}
    (hε : 0 < ε_v) (hv₀ : ε_v ^ 2 ≤ v₀) (hmono : v₀ ≤ v_τ) :
    |1 / Real.sqrt v_τ - 1 / Real.sqrt v₀| ≤ (v_τ - v₀) / (2 * ε_v ^ 3) := by
  have hv₀_pos : 0 < v₀ := (sq_pos_of_pos hε).trans_le hv₀
  have hvτ_pos : 0 < v_τ := hv₀_pos.trans_le hmono
  have hsqrt₀_ge : ε_v ≤ Real.sqrt v₀ := by
    rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt hv₀
  have hsqrtτ_ge : ε_v ≤ Real.sqrt v_τ := hsqrt₀_ge.trans (Real.sqrt_le_sqrt hmono)
  have hsqrt₀_pos : 0 < Real.sqrt v₀ := hε.trans_le hsqrt₀_ge
  have hsqrtτ_pos : 0 < Real.sqrt v_τ := hε.trans_le hsqrtτ_ge
  have hle : 1 / Real.sqrt v_τ ≤ 1 / Real.sqrt v₀ :=
    one_div_le_one_div_of_le hsqrt₀_pos (Real.sqrt_le_sqrt hmono)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hident :
      1 / Real.sqrt v₀ - 1 / Real.sqrt v_τ =
        (v_τ - v₀) / (Real.sqrt v_τ * Real.sqrt v₀ * (Real.sqrt v_τ + Real.sqrt v₀)) := by
    have hsum_pos : 0 < Real.sqrt v_τ + Real.sqrt v₀ := add_pos hsqrtτ_pos hsqrt₀_pos
    have hdiff : v_τ - v₀ =
        (Real.sqrt v_τ - Real.sqrt v₀) * (Real.sqrt v_τ + Real.sqrt v₀) := by
      nlinarith [Real.sq_sqrt hv₀_pos.le, Real.sq_sqrt hvτ_pos.le]
    rw [hdiff]
    field_simp [hsqrt₀_pos.ne', hsqrtτ_pos.ne', hsum_pos.ne']
  rw [hident]
  have hden : 2 * ε_v ^ 3 ≤ Real.sqrt v_τ * Real.sqrt v₀ * (Real.sqrt v_τ + Real.sqrt v₀) := by
    have hprod : ε_v * ε_v ≤ Real.sqrt v_τ * Real.sqrt v₀ :=
      mul_le_mul hsqrtτ_ge hsqrt₀_ge hε.le hsqrtτ_pos.le
    have hsum : 2 * ε_v ≤ Real.sqrt v_τ + Real.sqrt v₀ := by linarith
    calc
      2 * ε_v ^ 3 = (ε_v * ε_v) * (2 * ε_v) := by ring
      _ ≤ (Real.sqrt v_τ * Real.sqrt v₀) * (Real.sqrt v_τ + Real.sqrt v₀) :=
        mul_le_mul hprod hsum (by positivity) (by positivity)
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmono) (by positivity) hden

end FedLADA

/-! ### Closed-Loop Local and Global Rollouts of Algorithm 3 (`src/method.tex:120-133`) -/

section ClosedLoop

variable {d m : ℕ}

/-- Closed-loop local rollout of Algorithm 3 (`src/method.tex:120-133`), where at each
local step `k + 1` the stochastic gradient oracle `oracle (k + 1)` is evaluated at the
current local model `(closedLoopLocalRollout cfg x_0 v_0 g_a oracle k).x`. -/
def closedLoopLocalRollout (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → FedLADALocalState d
  | 0 => fedLADALocalInit x_0 v_0
  | k + 1 =>
    let st := closedLoopLocalRollout cfg x_0 v_0 g_a oracle k
    fedLADALocalStep cfg g_a st (oracle (k + 1) st.x)

/-- The feedback sequence `k ↦ g_{i,k}^t` induced by evaluating `oracle` along
`closedLoopLocalRollout`. -/
def closedLoopFeedback (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) :=
  fun k ↦ oracle k (closedLoopLocalRollout cfg x_0 v_0 g_a oracle (k - 1)).x

@[simp]
theorem closedLoopFeedback_one (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    closedLoopFeedback cfg x_0 v_0 g_a oracle 1 = oracle 1 x_0 := by
  simp [closedLoopFeedback, closedLoopLocalRollout, fedLADALocalInit_x]

/-- `fedLADALocalRollout` driven by `closedLoopFeedback` coincides with
`closedLoopLocalRollout` for every step `k : ℕ`. -/
theorem fedLADALocalRollout_closedLoopFeedback (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    fedLADALocalRollout cfg x_0 v_0 g_a
        (closedLoopFeedback cfg x_0 v_0 g_a oracle) k =
      closedLoopLocalRollout cfg x_0 v_0 g_a oracle k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [fedLADALocalRollout_succ, closedLoopLocalRollout, ih,
      closedLoopFeedback, Nat.add_sub_cancel]

/-- Closed-loop multi-round trajectory of Algorithm 3 (`fedLADARoundStep`) given a
sequence of active client subsets `S_seq : ℕ → Finset (Fin m)` and per-client
gradient oracles
`oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
def closedLoopGlobalRollout (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → FedLADAGlobalState d
  | 0 => fedLADAGlobalInit cfg x₀
  | t + 1 =>
    let st := closedLoopGlobalRollout cfg S_seq x₀ oracle t
    fedLADARoundStep cfg (S_seq t) st
      (fun i ↦ closedLoopFeedback cfg st.x st.v st.g_a (oracle t i))

/-- The multi-round feedback family `t i k ↦ g_{i,k}^t` induced by `closedLoopGlobalRollout`. -/
def closedLoopGlobalFeedback (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) :=
  fun t i ↦
    let st := closedLoopGlobalRollout cfg S_seq x₀ oracle t
    closedLoopFeedback cfg st.x st.v st.g_a (oracle t i)

/-- `fedLADARollout` driven by `closedLoopGlobalFeedback` coincides with
`closedLoopGlobalRollout` at every communication round `t : ℕ`. -/
theorem fedLADARollout_closedLoopGlobalFeedback (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) :
    fedLADARollout cfg S_seq x₀ (closedLoopGlobalFeedback cfg S_seq x₀ oracle) t =
      closedLoopGlobalRollout cfg S_seq x₀ oracle t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [fedLADARollout_succ, closedLoopGlobalRollout, ih]
    rfl

@[simp]
theorem closedLoopLocalRollout_zero (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    closedLoopLocalRollout cfg x_0 v_0 g_a oracle 0 = fedLADALocalInit x_0 v_0 := rfl

@[simp]
theorem closedLoopLocalRollout_succ (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    closedLoopLocalRollout cfg x_0 v_0 g_a oracle (k + 1) =
      let st := closedLoopLocalRollout cfg x_0 v_0 g_a oracle k
      fedLADALocalStep cfg g_a st (oracle (k + 1) st.x) := rfl

theorem closedLoopFeedback_def (cfg : FedLADAParams)
    (x_0 v_0 g_a : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    closedLoopFeedback cfg x_0 v_0 g_a oracle k =
      oracle k (closedLoopLocalRollout cfg x_0 v_0 g_a oracle (k - 1)).x := rfl

@[simp]
theorem closedLoopGlobalRollout_zero (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    closedLoopGlobalRollout cfg S_seq x₀ oracle 0 = fedLADAGlobalInit cfg x₀ := rfl

@[simp]
theorem closedLoopGlobalRollout_succ (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    closedLoopGlobalRollout cfg S_seq x₀ oracle (t + 1) =
      let st := closedLoopGlobalRollout cfg S_seq x₀ oracle t
      fedLADARoundStep cfg (S_seq t) st
        (fun i ↦ closedLoopFeedback cfg st.x st.v st.g_a (oracle t i)) := rfl

theorem closedLoopGlobalFeedback_def (cfg : FedLADAParams)
    (S_seq : ℕ → Finset (Fin m)) (x₀ : EuclideanSpace ℝ (Fin d))
    (oracle : ℕ → Fin m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) :
    closedLoopGlobalFeedback cfg S_seq x₀ oracle t i =
      let st := closedLoopGlobalRollout cfg S_seq x₀ oracle t
      closedLoopFeedback cfg st.x st.v st.g_a (oracle t i) := rfl

end ClosedLoop

end

end Papers.arxiv_2308_00522

