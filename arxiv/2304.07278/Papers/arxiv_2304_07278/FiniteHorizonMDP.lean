module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuling Yan, Yuxin Chen, Jianqing
   Fan, "Minimax-Optimal Reward-Agnostic Exploration in Reinforcement Learning",
   arXiv:2304.07278v2, https://arxiv.org/abs/2304.07278v2, DOI:
   https://doi.org/10.1287/moor.2024.0538. Original paper copyright (c) 2023–2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07278.OfflineRL
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Markov Decision Processes, Occupancies, and Value Decomposition

Formalization of finite-horizon inhomogeneous MDPs over finite state and action spaces `S`, `A`
with horizon `H : ℕ`: policies (`detToMarkovPolicy`), value and Q-functions (`policyV`, `policyQ`,
`detPolicyV`, `detPolicyQ`, `policyVInitial`, `detPolicyVInitial`), optimal values (`optV`, `optQ`,
`optDetPolicy`, `optVInitial`), episode trajectory PMF (`episodePrefixPMF`, `episodePMF`),
occupancy measures (`stateOcc`, `occ`, `detStateOcc`, `detOcc`), multi-step transitions
(`stateActionTrans`), VI-LCB telescoping regret decomposition, and Bellman total variance.

## Source correspondence

- `background.tex` (ll. 35–78).
- `analysis.tex`: Lemma 3 (ll. 98–129, 501–514, 780, 869).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2304_07278

/-! ### 1. Deterministic and Markovian policies -/

section Policies

/-- Embed a deterministic policy `π : Fin H → S → A` as a Markovian policy via `PMF.pure`. -/
def detToMarkovPolicy {H : ℕ} {S A : Type*} (π : Fin H → S → A) : Fin H → S → PMF A :=
  fun h s ↦ PMF.pure (π h s)

/-- Definitional unfolding of `detToMarkovPolicy`. -/
theorem detToMarkovPolicy_def {H : ℕ} {S A : Type*} (π : Fin H → S → A) :
    detToMarkovPolicy π = fun h s ↦ PMF.pure (π h s) := by rfl

/-- Pointwise evaluation of `detToMarkovPolicy`. -/
@[simp]
theorem detToMarkovPolicy_apply {H : ℕ} {S A : Type*} (π : Fin H → S → A) (h : Fin H)
    (s : S) : detToMarkovPolicy π h s = PMF.pure (π h s) := by rfl

/-- Expectation against `detToMarkovPolicy π h s` evaluates `f` at `π h s`. -/
theorem sum_detToMarkovPolicy_mul {H : ℕ} {S A : Type*} [Fintype A] (π : Fin H → S → A)
    (h : Fin H) (s : S) (f : A → ℝ) :
    ∑ a : A, (detToMarkovPolicy π h s a).toReal * f a = f (π h s) := by
  classical
  rw [Finset.sum_eq_single (π h s)] <;> simp +contextual [detToMarkovPolicy_apply, PMF.pure_apply]

end Policies

/-! ### 2. Value and Q-functions -/

section PolicyValues

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]

/-- State value function `V^π : Fin (H + 1) → S → ℝ` defined by backward induction. -/
def policyV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (j : Fin (H + 1)) : S → ℝ :=
  Fin.reverseInduction (fun _ ↦ (0 : ℝ))
    (fun h Vnext s ↦ ∑ a : A, (π h s a).toReal *
      (r h s a + weightMean (fun s' ↦ (P h s a s').toReal) Vnext)) j

/-- Definitional unfolding of `policyV`. -/
theorem policyV_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (j : Fin (H + 1)) :
    policyV P r π j = Fin.reverseInduction (fun _ ↦ (0 : ℝ))
      (fun h Vnext s ↦ ∑ a : A, (π h s a).toReal *
        (r h s a + weightMean (fun s' ↦ (P h s a s').toReal) Vnext)) j := by rfl

/-- Terminal value `V^π_H(s) = 0`. -/
@[simp]
theorem policyV_last (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (s : S) : policyV P r π (Fin.last H) s = 0 := by
  simp [policyV_def]

/-- Action-value function `Q^π_h(s, a) = r_h(s, a) + P_{h,s,a} V^π_{h+1}`. -/
def policyQ (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (h : Fin H) (s : S) (a : A) : ℝ :=
  r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (policyV P r π h.succ)

/-- Definitional unfolding of `policyQ`. -/
theorem policyQ_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) : policyQ P r π = fun h s a ↦
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (policyV P r π h.succ) := by rfl

/-- Pointwise evaluation of `policyQ`. -/
@[simp]
theorem policyQ_apply (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (h : Fin H) (s : S) (a : A) : policyQ P r π h s a =
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (policyV P r π h.succ) := by rfl

/-- Bellman step equation `V^π_h(s) = ∑ a, π_h(a | s) * Q^π_h(s, a)`. -/
@[simp]
theorem policyV_castSucc (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (h : Fin H) (s : S) :
    policyV P r π h.castSucc s = ∑ a : A, (π h s a).toReal * policyQ P r π h s a := by
  rw [policyV_def, Fin.reverseInduction_castSucc, ← policyV_def]; rfl

/-- Value function `V^π` of a deterministic policy `π : Fin H → S → A`. -/
def detPolicyV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (π : Fin H → S → A)
    (j : Fin (H + 1)) : S → ℝ := policyV P r (detToMarkovPolicy π) j

/-- Definitional unfolding of `detPolicyV`. -/
theorem detPolicyV_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (j : Fin (H + 1)) :
    detPolicyV P r π j = policyV P r (detToMarkovPolicy π) j := by rfl

/-- Action-value function `Q^π` of a deterministic policy `π : Fin H → S → A`. -/
def detPolicyQ (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (π : Fin H → S → A)
    (h : Fin H) (s : S) (a : A) : ℝ := policyQ P r (detToMarkovPolicy π) h s a

/-- Definitional unfolding of `detPolicyQ`. -/
theorem detPolicyQ_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) : detPolicyQ P r π = policyQ P r (detToMarkovPolicy π) := by rfl

/-- Pointwise evaluation of `detPolicyQ`. -/
@[simp]
theorem detPolicyQ_apply (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) : detPolicyQ P r π h s a =
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (detPolicyV P r π h.succ) := by
  rw [detPolicyQ_def, policyQ_apply, detPolicyV_def]

/-- Terminal value of a deterministic policy is `0`. -/
@[simp]
theorem detPolicyV_last (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (s : S) : detPolicyV P r π (Fin.last H) s = 0 := by
  simp [detPolicyV_def]

/-- Bellman recursion for a deterministic policy: `V^π_h(s) = Q^π_h(s, π_h(s))`. -/
@[simp]
theorem detPolicyV_castSucc (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (h : Fin H) (s : S) :
    detPolicyV P r π h.castSucc s = detPolicyQ P r π h s (π h s) := by
  rw [detPolicyV_def, policyV_castSucc, sum_detToMarkovPolicy_mul, detPolicyQ_def]

/-- Initial expected value `V^π_0(ρ) = ∑ s, ρ(s) * V^π_0(s)`. -/
def policyVInitial (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (ρ : PMF S) : ℝ :=
  weightMean (fun s ↦ (ρ s).toReal) (policyV P r π 0)

/-- Definitional unfolding of `policyVInitial`. -/
theorem policyVInitial_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (ρ : PMF S) :
    policyVInitial P r π ρ = weightMean (fun s ↦ (ρ s).toReal) (policyV P r π 0) := by rfl

/-- Initial expected value `V^π_0(ρ)` for a deterministic policy `π`. -/
def detPolicyVInitial (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (ρ : PMF S) : ℝ := policyVInitial P r (detToMarkovPolicy π) ρ

/-- Definitional unfolding of `detPolicyVInitial`. -/
theorem detPolicyVInitial_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (ρ : PMF S) :
    detPolicyVInitial P r π ρ = policyVInitial P r (detToMarkovPolicy π) ρ := by rfl

/-- Evaluation of `detPolicyVInitial` in terms of `detPolicyV`. -/
theorem detPolicyVInitial_eq (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → A) (ρ : PMF S) :
    detPolicyVInitial P r π ρ = weightMean (fun s ↦ (ρ s).toReal) (detPolicyV P r π 0) := by
  rw [detPolicyVInitial_def, policyVInitial_def, detPolicyV_def]

/-- Nonnegativity of `policyV` when all rewards are nonnegative. -/
theorem policyV_nonneg_of_nonneg (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a) (π : Fin H → S → PMF A) (j : Fin (H + 1)) (s : S) :
    0 ≤ policyV P r π j s := by
  induction j using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [policyV_castSucc]
    refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    rw [policyQ_apply, weightMean_def]
    exact add_nonneg (hr h s a)
      (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg (ih s'))

/-- Upper bound `policyV P r π j s ≤ (H - j.val) * M` whenever `r ≤ M`. -/
theorem policyV_le_mul_of_le (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ} {M : ℝ}
    (hr : ∀ h s a, r h s a ≤ M) (π : Fin H → S → PMF A) (j : Fin (H + 1)) (s : S) :
    policyV P r π j s ≤ (H - j.val : ℝ) * M := by
  induction j using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [policyV_castSucc]
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    rw [policyQ_apply]
    have hw : weightMean (fun s' ↦ (P h s a s').toReal) (policyV P r π h.succ) ≤
        (H - h.succ.val : ℝ) * M := by
      rw [weightMean_def]
      exact (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih s')
        ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one (P h s a), one_mul])
    have hmul : M + (H - h.succ.val : ℝ) * M = (H - h.castSucc.val : ℝ) * M := by
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    linarith [hr h s a, hw, hmul]

/-- Stage-wise bounds `0 ≤ policyV P r π j s ≤ H - j.val` for `[0, 1]` rewards. -/
theorem policyV_mem_Icc (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (π : Fin H → S → PMF A)
    (j : Fin (H + 1)) (s : S) :
    0 ≤ policyV P r π j s ∧ policyV P r π j s ≤ (H - j.val : ℝ) :=
  ⟨policyV_nonneg_of_nonneg P (fun h s a ↦ (hr h s a).1) π j s,
    by simpa only [mul_one] using policyV_le_mul_of_le P (fun h s a ↦ (hr h s a).2) π j s⟩

/-- Horizon upper bound `policyV P r π j s ≤ H` for `[0, 1]` rewards. -/
theorem policyV_le_horizon (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (π : Fin H → S → PMF A)
    (j : Fin (H + 1)) (s : S) : policyV P r π j s ≤ (H : ℝ) :=
  (policyV_mem_Icc P hr π j s).2.trans (by linarith [Nat.cast_nonneg (α := ℝ) j.val])

/-- Stage-wise bounds `0 ≤ policyQ P r π h s a ≤ H - h.val` for `[0, 1]` rewards. -/
theorem policyQ_mem_Icc (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (π : Fin H → S → PMF A)
    (h : Fin H) (s : S) (a : A) :
    0 ≤ policyQ P r π h s a ∧ policyQ P r π h s a ≤ (H - h.val : ℝ) := by
  rw [policyQ_apply]
  have hmean := weightMean_mem_Icc (fun _ ↦ ENNReal.toReal_nonneg)
    (PMF.sum_toReal_eq_one (P h s a)) fun s' ↦ policyV_mem_Icc P hr π h.succ s'
  have hsucc : (h.succ.val : ℝ) = (h.val : ℝ) + 1 := by simp
  exact ⟨by linarith [(hr h s a).1, hmean.1], by linarith [(hr h s a).2, hmean.2]⟩

end PolicyValues

/-! ### 3. Optimal values and deterministic optimal policy -/

section OptimalValues

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Optimal value function `V^⋆ : Fin (H + 1) → S → ℝ` defined by backward induction. -/
def optV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (j : Fin (H + 1)) : S → ℝ :=
  Fin.reverseInduction (fun _ ↦ (0 : ℝ))
    (fun h Vnext s ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) Vnext) j

/-- Definitional unfolding of `optV`. -/
theorem optV_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (j : Fin (H + 1)) :
    optV P r j = Fin.reverseInduction (fun _ ↦ (0 : ℝ))
      (fun h Vnext s ↦ Finset.univ.sup' Finset.univ_nonempty fun a ↦
        r h s a + weightMean (fun s' ↦ (P h s a s').toReal) Vnext) j := by rfl

/-- Terminal optimal value is `0`. -/
@[simp]
theorem optV_last (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (s : S) :
    optV P r (Fin.last H) s = 0 := by simp [optV_def]

/-- Optimal action-value function `Q^⋆_h(s, a) = r_h(s, a) + P_{h,s,a} V^⋆_{h+1}`. -/
def optQ (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) (a : A) : ℝ :=
  r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (optV P r h.succ)

/-- Definitional unfolding of `optQ`. -/
theorem optQ_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) : optQ P r = fun h s a ↦
    r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (optV P r h.succ) := by rfl

/-- Pointwise evaluation of `optQ`. -/
theorem optQ_apply (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) (a : A) : optQ P r h s a =
      r h s a + weightMean (fun s' ↦ (P h s a s').toReal) (optV P r h.succ) := by rfl

/-- Bellman optimality step equation `V^⋆_h(s) = sup_a Q^⋆_h(s, a)`. -/
@[simp]
theorem optV_castSucc (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) : optV P r h.castSucc s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optQ P r h s a) := by
  rw [optV_def, Fin.reverseInduction_castSucc, ← optV_def]; rfl

/-- Deterministic greedy optimal policy `π^⋆_h(s) ∈ argmax_a Q^⋆_h(s, a)`. -/
def optDetPolicy (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) : A :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ optQ P r h s a)).choose

/-- Definitional unfolding of `optDetPolicy`. -/
theorem optDetPolicy_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) : optDetPolicy P r h s =
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ optQ P r h s a)).choose := by rfl

/-- Optimal initial value `V^⋆_0(ρ) = ∑ s, ρ(s) * V^⋆_0(s)`. -/
def optVInitial (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (ρ : PMF S) : ℝ :=
  weightMean (fun s ↦ (ρ s).toReal) (optV P r 0)

/-- Definitional unfolding of `optVInitial`. -/
theorem optVInitial_def (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ) (ρ : PMF S) :
    optVInitial P r ρ = weightMean (fun s ↦ (ρ s).toReal) (optV P r 0) := by rfl

/-- `Q^⋆_h(s, a) ≤ V^⋆_h(s)` for every action `a : A`. -/
theorem optQ_le_optV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) (a : A) : optQ P r h s a ≤ optV P r h.castSucc s := by
  rw [optV_castSucc]; exact Finset.le_sup' (fun a' ↦ optQ P r h s a') (Finset.mem_univ a)

/-- `optDetPolicy` attains `optV` at every `(h, s)`. -/
@[simp]
theorem optQ_optDetPolicy_eq_optV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) : optQ P r h s (optDetPolicy P r h s) = optV P r h.castSucc s := by
  rw [optV_castSucc, optDetPolicy_def]
  exact (Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ optQ P r h s a)).choose_spec.2.symm

/-- Any Markovian policy has value at most `optV`. -/
theorem policyV_le_optV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (j : Fin (H + 1)) (s : S) : policyV P r π j s ≤ optV P r j s := by
  induction j using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [policyV_castSucc]
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul])
    refine le_trans ?_ (optQ_le_optV P r h s a)
    rw [policyQ_apply, optQ_apply, weightMean_def, weightMean_def]
    exact add_le_add le_rfl (Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg)

/-- Any Markovian policy has action-value at most `optQ`. -/
theorem policyQ_le_optQ (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (h : Fin H) (s : S) (a : A) :
    policyQ P r π h s a ≤ optQ P r h s a := by
  rw [policyQ_apply, optQ_apply, weightMean_def, weightMean_def]
  exact add_le_add le_rfl (Finset.sum_le_sum fun s' _ ↦
    mul_le_mul_of_nonneg_left (policyV_le_optV P r π h.succ s') ENNReal.toReal_nonneg)

/-- `detPolicyV` of `optDetPolicy` equals `optV`. -/
theorem detPolicyV_optDetPolicy_eq_optV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (j : Fin (H + 1)) (s : S) : detPolicyV P r (optDetPolicy P r) j s = optV P r j s := by
  induction j using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [detPolicyV_castSucc, detPolicyQ_apply, funext ih, ← optQ_apply]
    exact optQ_optDetPolicy_eq_optV P r h s

/-- `detPolicyQ` of `optDetPolicy` equals `optQ`. -/
theorem detPolicyQ_optDetPolicy_eq_optQ (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (h : Fin H) (s : S) (a : A) :
    detPolicyQ P r (optDetPolicy P r) h s a = optQ P r h s a := by
  rw [detPolicyQ_apply, funext (detPolicyV_optDetPolicy_eq_optV P r h.succ), optQ_apply]

/-- Initial value under any Markovian policy is bounded above by `optVInitial`. -/
theorem policyVInitial_le_optVInitial (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (π : Fin H → S → PMF A) (ρ : PMF S) : policyVInitial P r π ρ ≤ optVInitial P r ρ := by
  rw [policyVInitial_def, optVInitial_def, weightMean_def, weightMean_def]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (policyV_le_optV P r π 0 s) ENNReal.toReal_nonneg

/-- `detPolicyVInitial` of `optDetPolicy` equals `optVInitial`. -/
theorem detPolicyVInitial_optDetPolicy_eq_optVInitial (P : Fin H → S → A → PMF S)
    (r : Fin H → S → A → ℝ) (ρ : PMF S) :
    detPolicyVInitial P r (optDetPolicy P r) ρ = optVInitial P r ρ := by
  rw [detPolicyVInitial_eq, optVInitial_def]; congr 1
  exact funext (detPolicyV_optDetPolicy_eq_optV P r 0)

/-- `optV` is the supremum of `policyV` over all Markovian policies. -/
theorem optV_eq_iSup_policyV (P : Fin H → S → A → PMF S) (r : Fin H → S → A → ℝ)
    (j : Fin (H + 1)) (s : S) :
    optV P r j s = ⨆ π : Fin H → S → PMF A, policyV P r π j s := by
  refine le_antisymm ?_ (ciSup_le fun π ↦ policyV_le_optV P r π j s)
  have hbdd : BddAbove (Set.range fun π : Fin H → S → PMF A ↦ policyV P r π j s) :=
    ⟨optV P r j s, Set.forall_mem_range.mpr fun π ↦ policyV_le_optV P r π j s⟩
  exact (detPolicyV_optDetPolicy_eq_optV P r j s).symm.trans_le
    (le_ciSup hbdd (detToMarkovPolicy (optDetPolicy P r)))

/-- Nonnegativity of `optV` when all rewards are nonnegative. -/
theorem optV_nonneg_of_nonneg (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a) (j : Fin (H + 1)) (s : S) : 0 ≤ optV P r j s := by
  rw [← detPolicyV_optDetPolicy_eq_optV P r j s, detPolicyV_def]
  exact policyV_nonneg_of_nonneg P hr _ j s

/-- Stage-wise bounds `0 ≤ optV P r j s ≤ H - j.val` for `[0, 1]` rewards. -/
theorem optV_mem_Icc (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (j : Fin (H + 1)) (s : S) :
    0 ≤ optV P r j s ∧ optV P r j s ≤ (H - j.val : ℝ) := by
  rw [← detPolicyV_optDetPolicy_eq_optV P r j s, detPolicyV_def]
  exact policyV_mem_Icc P hr _ j s

/-- Horizon upper bound `optV P r j s ≤ H` for `[0, 1]` rewards. -/
theorem optV_le_horizon (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (j : Fin (H + 1)) (s : S) :
    optV P r j s ≤ (H : ℝ) :=
  (optV_mem_Icc P hr j s).2.trans (by linarith [Nat.cast_nonneg (α := ℝ) j.val])

end OptimalValues

/-! ### 4. Trajectory PMFs, occupancy measures, duality, and multi-step transitions -/

section TrajectoryAndOccupancy

/-- Joint PMF of prefix trajectories `((s₀, …, s_k), (a₀, …, a_{k-1}))` for `k ≤ H`. -/
def episodePrefixPMF {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) : ∀ k : ℕ, k ≤ H → PMF ((Fin (k + 1) → S) × (Fin k → A))
  | 0, _ => ρ.map fun s₀ ↦ (fun _ ↦ s₀, Fin.elim0)
  | k + 1, hk =>
    (episodePrefixPMF P ρ π k (Nat.le_of_succ_le hk)).bind fun τ ↦
      (π ⟨k, hk⟩ (τ.1 (Fin.last k))).bind fun a ↦
        (P ⟨k, hk⟩ (τ.1 (Fin.last k)) a).map fun sNext ↦ (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)

/-- Base step evaluation of `episodePrefixPMF` at `k = 0`. -/
@[simp]
theorem episodePrefixPMF_zero {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S)
    (ρ : PMF S) (π : Fin H → S → PMF A) (h0 : 0 ≤ H) :
    episodePrefixPMF P ρ π 0 h0 = ρ.map fun s₀ ↦ (fun _ ↦ s₀, Fin.elim0) := by rfl

/-- Inductive step evaluation of `episodePrefixPMF` at `k + 1`. -/
@[simp]
theorem episodePrefixPMF_succ {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S)
    (ρ : PMF S) (π : Fin H → S → PMF A) {k : ℕ} (hk : k + 1 ≤ H) :
    episodePrefixPMF P ρ π (k + 1) hk =
      (episodePrefixPMF P ρ π k (Nat.le_of_succ_le hk)).bind fun τ ↦
        (π ⟨k, hk⟩ (τ.1 (Fin.last k))).bind fun a ↦
          (P ⟨k, hk⟩ (τ.1 (Fin.last k)) a).map fun sNext ↦
            (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a) := by rfl

/-- Full-horizon episode trajectory distribution over `(Fin (H + 1) → S) × (Fin H → A)`. -/
def episodePMF {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) : PMF ((Fin (H + 1) → S) × (Fin H → A)) :=
  episodePrefixPMF P ρ π H le_rfl

/-- Definitional unfolding of `episodePMF`. -/
theorem episodePMF_def {H : ℕ} {S A : Type*} (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) : episodePMF P ρ π = episodePrefixPMF P ρ π H le_rfl := by rfl

private def prefixProj {S A : Type*} {k m : ℕ} (hkm : k ≤ m)
    (τ : (Fin (m + 1) → S) × (Fin m → A)) : (Fin (k + 1) → S) × (Fin k → A) :=
  (fun i ↦ τ.1 (Fin.castLE (Nat.succ_le_succ hkm) i), fun i ↦ τ.2 (Fin.castLE hkm i))

private lemma prefixProj_snoc {S A : Type*} {k m : ℕ} (hkm : k ≤ m)
    (τ : (Fin (m + 1) → S) × (Fin m → A)) (sNext : S) (a : A) :
    prefixProj (Nat.le_succ_of_le hkm) (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a) =
      prefixProj hkm τ := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · dsimp [prefixProj]
    rw [show Fin.castLE (Nat.succ_le_succ (Nat.le_succ_of_le hkm)) i =
        (Fin.castLE (Nat.succ_le_succ hkm) i).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  · dsimp [prefixProj]
    rw [show Fin.castLE (Nat.le_succ_of_le hkm) i = (Fin.castLE hkm i).castSucc from Fin.ext rfl,
      Fin.snoc_castSucc]

private lemma episodePrefixPMF_map_prefixProj {H : ℕ} {S A : Type*}
    (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    {k m : ℕ} (hk : k ≤ H) (hkm : k ≤ m) (hm : m ≤ H) :
    (episodePrefixPMF P ρ π m hm).map (prefixProj hkm) = episodePrefixPMF P ρ π k hk := by
  induction m with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkm; exact PMF.map_id _
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact PMF.map_id _
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [episodePrefixPMF_succ, PMF.map_bind]
      have hsub : (fun τ ↦ ((π ⟨m, hm⟩ (τ.1 (Fin.last m))).bind fun a ↦
            (P ⟨m, hm⟩ (τ.1 (Fin.last m)) a).map fun sNext ↦
              (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)).map (prefixProj hkm)) =
          fun τ ↦ PMF.pure (prefixProj hkm' τ) := by
        ext1 τ; rw [PMF.map_bind]
        have hconst : (fun a ↦ ((P ⟨m, hm⟩ (τ.1 (Fin.last m)) a).map fun sNext ↦
            (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)).map (prefixProj hkm)) =
            fun _ ↦ PMF.pure (prefixProj hkm' τ) := by
          ext1 a; rw [PMF.map_comp]
          have hfn : (prefixProj hkm ∘ fun sNext ↦ (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)) =
              Function.const S (prefixProj hkm' τ) :=
            funext fun sNext ↦ prefixProj_snoc hkm' τ sNext a
          rw [hfn, PMF.map_const]
        simp_rw [hconst, PMF.bind_const]
      rw [hsub]; exact (PMF.bind_pure_comp _ _).trans (ih hkm' (Nat.le_of_succ_le hm))

section Occupancy

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]

/-- Marginal state occupancy distribution `d^π_j(s)` at stage `j : Fin (H + 1)`. -/
def stateOcc (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (j : Fin (H + 1)) : S → ℝ :=
  Fin.induction (fun s ↦ (ρ s).toReal)
    (fun h d s ↦ ∑ sPrev : S, ∑ aPrev : A,
      d sPrev * (π h sPrev aPrev).toReal * (P h sPrev aPrev s).toReal) j

/-- Definitional unfolding of `stateOcc`. -/
theorem stateOcc_def (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (j : Fin (H + 1)) : stateOcc P ρ π j = Fin.induction (fun s ↦ (ρ s).toReal)
      (fun h d s ↦ ∑ sPrev : S, ∑ aPrev : A,
        d sPrev * (π h sPrev aPrev).toReal * (P h sPrev aPrev s).toReal) j := by rfl

/-- Initial state occupancy reduces to `ρ`. -/
@[simp]
theorem stateOcc_zero (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (s : S) : stateOcc P ρ π 0 s = (ρ s).toReal := by simp [stateOcc_def]

/-- Forward Chapman step equation for `stateOcc`. -/
@[simp]
theorem stateOcc_succ (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (h : Fin H) (s : S) : stateOcc P ρ π h.succ s = ∑ sPrev : S, ∑ aPrev : A,
      stateOcc P ρ π h.castSucc sPrev * (π h sPrev aPrev).toReal *
        (P h sPrev aPrev s).toReal := by
  rw [stateOcc_def, Fin.induction_succ, ← stateOcc_def]

/-- State-action occupancy distribution `d^π_h(s, a) = d^π_h(s) * π_h(a | s)`. -/
def occ (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (h : Fin H) (s : S) (a : A) : ℝ := stateOcc P ρ π h.castSucc s * (π h s a).toReal

/-- Definitional unfolding of `occ`. -/
theorem occ_def (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A) :
    occ P ρ π = fun h s a ↦ stateOcc P ρ π h.castSucc s * (π h s a).toReal := by rfl

/-- Pointwise evaluation of `occ`. -/
@[simp]
theorem occ_apply (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (h : Fin H) (s : S) (a : A) :
    occ P ρ π h s a = stateOcc P ρ π h.castSucc s * (π h s a).toReal := by rfl

/-- State occupancy distribution for a deterministic policy `π : Fin H → S → A`. -/
def detStateOcc (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A)
    (j : Fin (H + 1)) : S → ℝ := stateOcc P ρ (detToMarkovPolicy π) j

/-- Definitional unfolding of `detStateOcc`. -/
theorem detStateOcc_def (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A)
    (j : Fin (H + 1)) : detStateOcc P ρ π j = stateOcc P ρ (detToMarkovPolicy π) j := by rfl

/-- Initial deterministic state occupancy reduces to `ρ`. -/
@[simp]
theorem detStateOcc_zero (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A)
    (s : S) : detStateOcc P ρ π 0 s = (ρ s).toReal := by simp [detStateOcc_def]

/-- Forward step equation for `detStateOcc`. -/
@[simp]
theorem detStateOcc_succ (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A)
    (h : Fin H) (s : S) : detStateOcc P ρ π h.succ s =
      ∑ sPrev : S, detStateOcc P ρ π h.castSucc sPrev * (P h sPrev (π h sPrev) s).toReal := by
  rw [detStateOcc_def, stateOcc_succ]
  refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_detToMarkovPolicy_mul, ← detStateOcc_def]

/-- State-action occupancy distribution for a deterministic policy `π : Fin H → S → A`. -/
def detOcc (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A)
    (h : Fin H) (s : S) (a : A) : ℝ := occ P ρ (detToMarkovPolicy π) h s a

/-- Definitional unfolding of `detOcc`. -/
theorem detOcc_def (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A) :
    detOcc P ρ π = occ P ρ (detToMarkovPolicy π) := by rfl

/-- Pointwise evaluation of `detOcc`. -/
@[simp]
theorem detOcc_apply [DecidableEq A] (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → A) (h : Fin H) (s : S) (a : A) :
    detOcc P ρ π h s a = if a = π h s then detStateOcc P ρ π h.castSucc s else 0 := by
  rw [detOcc_def, occ_apply, detStateOcc_def, detToMarkovPolicy_apply, PMF.pure_apply]
  split_ifs <;> simp

/-- Summing a function against `detOcc` collapses the action sum to `a = π h s`. -/
theorem sum_detOcc_mul (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → A)
    (h : Fin H) (f : S → A → ℝ) : ∑ s : S, ∑ a : A, detOcc P ρ π h s a * f s a =
      ∑ s : S, detStateOcc P ρ π h.castSucc s * f s (π h s) := by
  classical
  exact Finset.sum_congr rfl fun s _ ↦ by simp [detOcc_apply]

/-- Nonnegativity of `stateOcc`. -/
theorem stateOcc_nonneg (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (j : Fin (H + 1)) (s : S) : 0 ≤ stateOcc P ρ π j s := by
  induction j using Fin.induction generalizing s with
  | zero => simp [ENNReal.toReal_nonneg]
  | succ h ih =>
    rw [stateOcc_succ]
    exact Finset.sum_nonneg fun sPrev _ ↦ Finset.sum_nonneg fun aPrev _ ↦
      mul_nonneg (mul_nonneg (ih sPrev) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- `stateOcc` sums to `1` at every stage `j : Fin (H + 1)`. -/
theorem sum_stateOcc_eq_one (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) (j : Fin (H + 1)) : ∑ s : S, stateOcc P ρ π j s = 1 := by
  induction j using Fin.induction with
  | zero => simp [PMF.sum_toReal_eq_one]
  | succ h ih =>
    simp_rw [stateOcc_succ]; rw [Finset.sum_comm]
    have hswap : ∀ sPrev : S, (∑ s : S, ∑ aPrev : A, stateOcc P ρ π h.castSucc sPrev *
        (π h sPrev aPrev).toReal * (P h sPrev aPrev s).toReal) =
        stateOcc P ρ π h.castSucc sPrev := fun sPrev ↦ by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    simp_rw [hswap]; exact ih

/-- Nonnegativity of `occ`. -/
theorem occ_nonneg (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (h : Fin H) (s : S) (a : A) : 0 ≤ occ P ρ π h s a :=
  mul_nonneg (stateOcc_nonneg P ρ π h.castSucc s) ENNReal.toReal_nonneg

/-- `occ` sums to `1` over `(s, a)` at every step `h : Fin H`. -/
theorem sum_occ_eq_one (P : Fin H → S → A → PMF S) (ρ : PMF S) (π : Fin H → S → PMF A)
    (h : Fin H) : ∑ s : S, ∑ a : A, occ P ρ π h s a = 1 := by
  simp_rw [occ_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  exact sum_stateOcc_eq_one P ρ π h.castSucc

private lemma pmf_bind_toReal {α β : Type*} [Fintype α] (p : PMF α) (f : α → PMF β)
    (b : β) : ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b)]
  simp [ENNReal.toReal_mul]

private lemma episodePrefixPMF_last_state_toReal (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) (k : ℕ) (hk : k ≤ H) (s : S) :
    (((episodePrefixPMF P ρ π k hk).map fun τ ↦ τ.1 (Fin.last k)) s).toReal =
      stateOcc P ρ π ⟨k, Nat.lt_succ_of_le hk⟩ s := by
  induction k generalizing s with
  | zero =>
    rw [episodePrefixPMF_zero, PMF.map_comp]
    exact (PMF.map_id ρ).symm ▸ (stateOcc_zero P ρ π s).symm
  | succ k ih =>
    have hstep : (episodePrefixPMF P ρ π (k + 1) hk).map (fun τ ↦ τ.1 (Fin.last (k + 1))) =
        ((episodePrefixPMF P ρ π k (Nat.le_of_succ_le hk)).map
          fun τ ↦ τ.1 (Fin.last k)).bind fun sPrev ↦
          (π ⟨k, hk⟩ sPrev).bind fun aPrev ↦ P ⟨k, hk⟩ sPrev aPrev := by
      rw [episodePrefixPMF_succ, PMF.map_bind]
      refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
      congr 1; ext1 τ; rw [PMF.map_bind]; congr 1; ext1 a; rw [PMF.map_comp]
      have hid : (fun τ' : (Fin (k + 2) → S) × (Fin (k + 1) → A) ↦ τ'.1 (Fin.last (k + 1))) ∘
          (fun sNext ↦ (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a)) = id :=
        funext fun sNext ↦ by simp
      rw [hid, PMF.map_id]
    rw [hstep, pmf_bind_toReal]
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (H + 1)) = (⟨k, hk⟩ : Fin H).succ := rfl
    rw [hsucc, stateOcc_succ]
    refine Finset.sum_congr rfl fun sPrev _ ↦ ?_
    rw [pmf_bind_toReal, ih (Nat.le_of_succ_le hk) sPrev, Finset.mul_sum]
    simp_rw [← mul_assoc]; rfl

/-- `stateOcc` equals the marginal state probability under `episodePMF`. -/
theorem stateOcc_eq_map_episodePMF (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) (j : Fin (H + 1)) (s : S) :
    stateOcc P ρ π j s = ((episodePMF P ρ π).map (fun τ ↦ τ.1 j) s).toReal := by
  have hj : j.val ≤ H := Nat.le_of_lt_succ j.isLt
  have hcomp : (fun τ : (Fin (H + 1) → S) × (Fin H → A) ↦ τ.1 j) =
      (fun τ' : (Fin (j.val + 1) → S) × (Fin j.val → A) ↦ τ'.1 (Fin.last j.val)) ∘
        prefixProj hj := by ext1 τ; exact congr_arg τ.1 (Fin.ext rfl)
  rw [episodePMF_def, hcomp, ← PMF.map_comp,
    episodePrefixPMF_map_prefixProj P ρ π hj hj le_rfl,
    episodePrefixPMF_last_state_toReal]

/-- `occ` equals the marginal state-action pair probability under `episodePMF`. -/
theorem occ_eq_map_episodePMF (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) (h : Fin H) (s : S) (a : A) :
    occ P ρ π h s a =
      ((episodePMF P ρ π).map (fun τ ↦ (τ.1 h.castSucc, τ.2 h)) (s, a)).toReal := by
  classical
  have hcomp : (fun τ : (Fin (H + 1) → S) × (Fin H → A) ↦ (τ.1 h.castSucc, τ.2 h)) =
      (fun τ' : (Fin (h.val + 2) → S) × (Fin (h.val + 1) → A) ↦
        (τ'.1 (Fin.last h.val).castSucc, τ'.2 (Fin.last h.val))) ∘ prefixProj h.isLt := by
    ext1 τ; exact Prod.ext (congr_arg τ.1 (Fin.ext rfl)) (congr_arg τ.2 (Fin.ext rfl))
  have hmarg : (episodePrefixPMF P ρ π (h.val + 1) h.isLt).map
        (fun τ' : (Fin (h.val + 2) → S) × (Fin (h.val + 1) → A) ↦
          (τ'.1 (Fin.last h.val).castSucc, τ'.2 (Fin.last h.val))) =
      ((episodePrefixPMF P ρ π h.val h.isLt.le).map fun τ ↦ τ.1 (Fin.last h.val)).bind
        fun s' ↦ (π h s').map fun a' ↦ (s', a') := by
    rw [episodePrefixPMF_succ, PMF.map_bind]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    congr 1; ext1 τ; rw [PMF.map_bind]; congr 1; ext1 a'; rw [PMF.map_comp]
    have hfn : (fun τ' : (Fin (h.val + 2) → S) × (Fin (h.val + 1) → A) ↦
        (τ'.1 (Fin.last h.val).castSucc, τ'.2 (Fin.last h.val))) ∘
        (fun sNext ↦ (Fin.snoc τ.1 sNext, Fin.snoc τ.2 a')) =
        Function.const S (τ.1 (Fin.last h.val), a') :=
      funext fun sNext ↦ by simp
    rw [hfn, PMF.map_const]; rfl
  rw [episodePMF_def, hcomp, ← PMF.map_comp,
    episodePrefixPMF_map_prefixProj P ρ π h.isLt h.isLt le_rfl, hmarg, pmf_bind_toReal]
  have hterm : ∀ s' : S, (((π h s').map fun a' ↦ (s', a')) (s, a)).toReal =
      if s' = s then (π h s a).toReal else 0 := fun s' ↦ by
    rw [PMF.map_apply, tsum_fintype]
    by_cases hs : s' = s
    · subst hs; rw [ite_eq_left_iff.mpr (by simp), Finset.sum_eq_single a] <;>
        simp +contextual [eq_comm]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (hs h').elim), Finset.sum_eq_zero] <;>
        simp [Ne.symm hs]
  simp_rw [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [episodePrefixPMF_last_state_toReal, occ_apply]; rfl

private lemma sum_ite_pair {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (b₀ : β) (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, if a = a₀ ∧ b = b₀ then f a b else 0) = f a₀ b₀ := by
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀] <;> simp +contextual
  · intro a _ ha; simp [ha]
  · simp

private lemma sum_swap_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (F : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d := by
  calc ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, F a b c d
      = ∑ a : α, ∑ c : γ, ∑ b : β, ∑ d : δ, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ a : α, ∑ d : δ, ∑ b : β, F a b c d := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_stateOcc_mul_policyV_castSucc (P : Fin H → S → A → PMF S)
    (r : Fin H → S → A → ℝ) (π : Fin H → S → PMF A) (ρ : PMF S) (h : Fin H) :
    ∑ s : S, stateOcc P ρ π h.castSucc s * policyV P r π h.castSucc s =
      (∑ s : S, ∑ a : A, occ P ρ π h s a * r h s a) +
        ∑ s' : S, stateOcc P ρ π h.succ s' * policyV P r π h.succ s' := by
  calc ∑ s : S, stateOcc P ρ π h.castSucc s * policyV P r π h.castSucc s
      = ∑ s : S, ∑ a : A, occ P ρ π h s a *
          (r h s a + ∑ s' : S, (P h s a s').toReal * policyV P r π h.succ s') := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [policyV_castSucc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [policyQ_apply, weightMean_def, occ_apply, mul_assoc]
    _ = (∑ s : S, ∑ a : A, occ P ρ π h s a * r h s a) +
          ∑ s : S, ∑ a : A, ∑ s' : S,
            occ P ρ π h s a * (P h s a s').toReal * policyV P r π h.succ s' := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ = (∑ s : S, ∑ a : A, occ P ρ π h s a * r h s a) +
          ∑ s' : S, stateOcc P ρ π h.succ s' * policyV P r π h.succ s' := by
        congr 1
        calc ∑ s : S, ∑ a : A, ∑ s' : S,
                occ P ρ π h s a * (P h s a s').toReal * policyV P r π h.succ s'
            = ∑ s : S, ∑ s' : S, ∑ a : A,
                occ P ρ π h s a * (P h s a s').toReal * policyV P r π h.succ s' :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s' : S, ∑ s : S, ∑ a : A,
                occ P ρ π h s a * (P h s a s').toReal * policyV P r π h.succ s' :=
              Finset.sum_comm
          _ = ∑ s' : S, stateOcc P ρ π h.succ s' * policyV P r π h.succ s' := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [stateOcc_succ, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by rw [occ_apply]

/-- **Occupancy-value duality**: expected initial value equals expected cumulative reward against
`occ`. -/
theorem policyVInitial_eq_sum_occ_mul_reward (P : Fin H → S → A → PMF S)
    (r : Fin H → S → A → ℝ) (π : Fin H → S → PMF A) (ρ : PMF S) :
    policyVInitial P r π ρ =
      ∑ h : Fin H, ∑ s : S, ∑ a : A, occ P ρ π h s a * r h s a := by
  have htel : ∀ j : Fin (H + 1), ∑ s : S, stateOcc P ρ π j s * policyV P r π j s =
      ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ s : S, ∑ a : A, occ P ρ π h s a * r h s a := fun j ↦ by
    induction j using Fin.reverseInduction with
    | last =>
      have hfilt : Finset.univ.filter (fun h : Fin H ↦ (Fin.last H).val ≤ h.val) = ∅ := by
        ext h; simp [Nat.not_le_of_lt h.isLt]
      rw [hfilt]; simp
    | cast h ih =>
      rw [sum_stateOcc_mul_policyV_castSucc, ih]
      have hsplit : Finset.univ.filter (fun k : Fin H ↦ h.castSucc.val ≤ k.val) =
          insert h (Finset.univ.filter (fun k : Fin H ↦ h.succ.val ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : Finset.univ.filter (fun h : Fin H ↦ (0 : Fin (H + 1)).val ≤ h.val) = Finset.univ := by
    ext h; simp
  rw [policyVInitial_def, weightMean_def]
  have heq := htel 0; simp only [stateOcc_zero] at heq; rwa [h0] at heq

/-- **Deterministic occupancy-value duality**. -/
theorem detPolicyVInitial_eq_sum_detOcc_mul_reward (P : Fin H → S → A → PMF S)
    (r : Fin H → S → A → ℝ) (π : Fin H → S → A) (ρ : PMF S) :
    detPolicyVInitial P r π ρ =
      ∑ h : Fin H, ∑ s : S, ∑ a : A, detOcc P ρ π h s a * r h s a :=
  policyVInitial_eq_sum_occ_mul_reward P r (detToMarkovPolicy π) ρ

end Occupancy

section MultiStepTransitions

variable {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- Multi-step state-action transition probability `P^π_{j → h}(s, a | s', a')` (set to `0`
when `h.val < j.val`). -/
def stateActionTrans (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    (j : Fin H) (s' : S) (a' : A) (h : Fin H) (s : S) (a : A) : ℝ :=
  match H, j, P, π, h with
  | 0, j, _, _, _ => j.elim0
  | _ + 1, j, P, π, h =>
    Fin.induction
      (fun s₁ a₁ ↦ if j.val = 0 ∧ s₁ = s' ∧ a₁ = a' then 1 else 0)
      (fun k prev s₁ a₁ ↦
        if j = k.succ then (if s₁ = s' ∧ a₁ = a' then 1 else 0)
        else if j.val ≤ k.val then
          ∑ sPrev : S, ∑ aPrev : A,
            prev sPrev aPrev * (P k.castSucc sPrev aPrev s₁).toReal * (π k.succ s₁ a₁).toReal
        else 0)
      h s a

/-- Definitional unfolding of `stateActionTrans` for positive horizon `H = n + 1`. -/
theorem stateActionTrans_def {n : ℕ} (P : Fin (n + 1) → S → A → PMF S)
    (π : Fin (n + 1) → S → PMF A) (j : Fin (n + 1)) (s' : S) (a' : A)
    (h : Fin (n + 1)) (s : S) (a : A) :
    stateActionTrans P π j s' a' h s a =
      Fin.induction
        (fun s₁ a₁ ↦ if j.val = 0 ∧ s₁ = s' ∧ a₁ = a' then 1 else 0)
        (fun k prev s₁ a₁ ↦
          if j = k.succ then (if s₁ = s' ∧ a₁ = a' then 1 else 0)
          else if j.val ≤ k.val then
            ∑ sPrev : S, ∑ aPrev : A,
              prev sPrev aPrev * (P k.castSucc sPrev aPrev s₁).toReal * (π k.succ s₁ a₁).toReal
          else 0)
        h s a := by rfl

/-- `stateActionTrans` vanishes whenever `h.val < j.val`. -/
theorem stateActionTrans_of_lt (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    {j h : Fin H} (hlt : h.val < j.val) (s' s : S) (a' a : A) :
    stateActionTrans P π j s' a' h s a = 0 := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    induction h using Fin.induction with
    | zero => simp [stateActionTrans_def]; omega
    | succ k _ =>
      have h1 : j ≠ k.succ := fun heq ↦ absurd hlt (by subst heq; omega)
      have h2 : ¬ j.val ≤ k.val := by simp only [Fin.val_succ] at hlt; omega
      simp [stateActionTrans_def, h1, h2]

/-- Base identity `P^π_{j → j}(s, a | s', a') = 𝟙{s = s' ∧ a = a'}`. -/
@[simp]
theorem stateActionTrans_self (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    (j : Fin H) (s' s : S) (a' a : A) :
    stateActionTrans P π j s' a' j s a = if s = s' ∧ a = a' then 1 else 0 := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => simp [stateActionTrans_def]
    | succ k _ => simp [stateActionTrans_def]

/-- Forward Chapman step equation for `stateActionTrans`. -/
theorem stateActionTrans_succ (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    {j hPrev h : Fin H} (hj : j.val ≤ hPrev.val) (hh : h.val = hPrev.val + 1)
    (s' s : S) (a' a : A) :
    stateActionTrans P π j s' a' h s a =
      ∑ sPrev : S, ∑ aPrev : A, stateActionTrans P π j s' a' hPrev sPrev aPrev *
        (P hPrev sPrev aPrev s).toReal * (π h s a).toReal := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    let k : Fin n := ⟨hPrev.val, by omega⟩
    have hPrev_eq : hPrev = k.castSucc := Fin.ext rfl
    have h_eq : h = k.succ := Fin.ext (by simp [k, hh])
    rw [hPrev_eq, h_eq, stateActionTrans_def, Fin.induction_succ]
    have hne : j ≠ k.succ := fun heq ↦ by
      have : hPrev.val = k.val := rfl
      rw [heq, Fin.val_succ] at hj; omega
    have hj' : j.val ≤ k.val := hj
    simp only [hne, ↓reduceIte, hj']
    simp_rw [← stateActionTrans_def]

/-- Nonnegativity of `stateActionTrans`. -/
theorem stateActionTrans_nonneg (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    (j : Fin H) (s' : S) (a' : A) (h : Fin H) (s : S) (a : A) :
    0 ≤ stateActionTrans P π j s' a' h s a := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    induction h using Fin.induction generalizing s a with
    | zero =>
      by_cases hj : j = 0
      · subst hj; rw [stateActionTrans_self]; split_ifs <;> norm_num
      · exact (stateActionTrans_of_lt P π
          (Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)) s' s a' a).ge
    | succ k ih =>
      rcases lt_trichotomy k.succ.val j.val with hlt | heq | hgt
      · rw [stateActionTrans_of_lt P π hlt]
      · obtain rfl : j = k.succ := Fin.ext heq.symm
        rw [stateActionTrans_self]; split_ifs <;> norm_num
      · have hj' : j.val ≤ k.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hgt ⊢; omega
        rw [stateActionTrans_succ P π hj' (Fin.val_succ k)]
        exact Finset.sum_nonneg fun sPrev _ ↦ Finset.sum_nonneg fun aPrev _ ↦
          mul_nonneg (mul_nonneg (ih sPrev aPrev) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- `stateActionTrans` sums to `1` over `(s, a)` whenever `j.val ≤ h.val`. -/
theorem sum_stateActionTrans_eq_one (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    {j h : Fin H} (hj : j.val ≤ h.val) (s' : S) (a' : A) :
    ∑ s : S, ∑ a : A, stateActionTrans P π j s' a' h s a = 1 := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    induction h using Fin.induction with
    | zero =>
      obtain rfl : j = 0 := Fin.ext (by simp at hj; omega)
      simpa [stateActionTrans_self] using sum_ite_pair s' a' fun _ _ ↦ (1 : ℝ)
    | succ k ih =>
      rcases hj.eq_or_lt with heq | hgt
      · obtain rfl : j = k.succ := Fin.ext heq
        simpa [stateActionTrans_self] using sum_ite_pair s' a' fun _ _ ↦ (1 : ℝ)
      · have hj' : j.val ≤ k.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hgt ⊢; omega
        simp_rw [stateActionTrans_succ P π (hPrev := k.castSucc) (h := k.succ) hj'
          (Fin.val_succ k)]
        calc ∑ s : S, ∑ a : A, ∑ sPrev : S, ∑ aPrev : A,
              stateActionTrans P π j s' a' k.castSucc sPrev aPrev *
                (P k.castSucc sPrev aPrev s).toReal * (π k.succ s a).toReal
            = ∑ s : S, ∑ sPrev : S, ∑ aPrev : A,
                stateActionTrans P π j s' a' k.castSucc sPrev aPrev *
                  (P k.castSucc sPrev aPrev s).toReal := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hinner : ∀ a : A, (∑ sPrev : S, ∑ aPrev : A,
                  stateActionTrans P π j s' a' k.castSucc sPrev aPrev *
                    (P k.castSucc sPrev aPrev s).toReal * (π k.succ s a).toReal) =
                  (∑ sPrev : S, ∑ aPrev : A,
                    stateActionTrans P π j s' a' k.castSucc sPrev aPrev *
                      (P k.castSucc sPrev aPrev s).toReal) * (π k.succ s a).toReal := fun a ↦ by
                simp_rw [← Finset.sum_mul]
              simp_rw [hinner, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          _ = ∑ sPrev : S, ∑ aPrev : A,
                stateActionTrans P π j s' a' k.castSucc sPrev aPrev := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
              refine Finset.sum_congr rfl fun sPrev _ ↦ Finset.sum_congr rfl fun aPrev _ ↦ ?_
              rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
          _ = 1 := ih hj'

/-- Pointwise upper bound `stateActionTrans P π j s' a' h s a ≤ 1`. -/
theorem stateActionTrans_le_one (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    (j : Fin H) (s' : S) (a' : A) (h : Fin H) (s : S) (a : A) :
    stateActionTrans P π j s' a' h s a ≤ 1 := by
  by_cases hlt : h.val < j.val
  · rw [stateActionTrans_of_lt P π hlt]; exact zero_le_one
  · calc stateActionTrans P π j s' a' h s a
        ≤ ∑ a₁ : A, stateActionTrans P π j s' a' h s a₁ :=
          Finset.single_le_sum (fun a₁ _ ↦ stateActionTrans_nonneg P π j s' a' h s a₁)
            (Finset.mem_univ a)
      _ ≤ ∑ s₁ : S, ∑ a₁ : A, stateActionTrans P π j s' a' h s₁ a₁ :=
          Finset.single_le_sum (fun s₁ _ ↦ Finset.sum_nonneg fun a₁ _ ↦
            stateActionTrans_nonneg P π j s' a' h s₁ a₁) (Finset.mem_univ s)
      _ = 1 := sum_stateActionTrans_eq_one P π (Nat.le_of_not_lt hlt) s' a'

/-- Push-forward of `occ` along `stateActionTrans` for `j.val ≤ h.val`. -/
theorem sum_occ_mul_stateActionTrans (P : Fin H → S → A → PMF S) (ρ : PMF S)
    (π : Fin H → S → PMF A) {j h : Fin H} (hj : j.val ≤ h.val) (s : S) (a : A) :
    ∑ s' : S, ∑ a' : A, occ P ρ π j s' a' * stateActionTrans P π j s' a' h s a =
      occ P ρ π h s a := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    induction h using Fin.induction generalizing s a with
    | zero =>
      obtain rfl : j = 0 := Fin.ext (by simp at hj; omega)
      simpa [stateActionTrans_self, mul_ite, mul_one, mul_zero, eq_comm] using
        sum_ite_pair s a (occ P ρ π 0)
    | succ k ih =>
      rcases hj.eq_or_lt with heq | hgt
      · obtain rfl : j = k.succ := Fin.ext heq
        simpa [stateActionTrans_self, mul_ite, mul_one, mul_zero, eq_comm] using
          sum_ite_pair s a (occ P ρ π k.succ)
      · have hj' : j.val ≤ k.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hgt ⊢; omega
        simp_rw [stateActionTrans_succ P π (hPrev := k.castSucc) (h := k.succ) hj'
          (Fin.val_succ k), Finset.mul_sum]
        rw [sum_swap_four]
        have hstep : ∀ sPrev aPrev, (∑ s' : S, ∑ a' : A, occ P ρ π j s' a' *
            (stateActionTrans P π j s' a' k.castSucc sPrev aPrev *
              (P k.castSucc sPrev aPrev s).toReal * (π k.succ s a).toReal)) =
            occ P ρ π k.castSucc sPrev aPrev * (P k.castSucc sPrev aPrev s).toReal *
              (π k.succ s a).toReal := fun sPrev aPrev ↦ by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ih sPrev aPrev hj']
        simp_rw [hstep, ← Finset.sum_mul, occ_apply,
          show k.succ.castSucc = k.castSucc.succ from rfl, stateOcc_succ]

/-- Chapman–Kolmogorov composition for `stateActionTrans` when `j.val ≤ k.val ≤ h.val`. -/
theorem stateActionTrans_chapman (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    {j k h : Fin H} (hjk : j.val ≤ k.val) (hkh : k.val ≤ h.val) (s' s : S) (a' a : A) :
    ∑ sMid : S, ∑ aMid : A, stateActionTrans P π j s' a' k sMid aMid *
        stateActionTrans P π k sMid aMid h s a = stateActionTrans P π j s' a' h s a := by
  cases H with
  | zero => exact j.elim0
  | succ n =>
    induction h using Fin.induction generalizing s a with
    | zero =>
      obtain rfl : k = 0 := Fin.ext (by simp at hkh; omega)
      simpa [stateActionTrans_self, mul_ite, mul_one, mul_zero, eq_comm] using
        sum_ite_pair s a (stateActionTrans P π j s' a' 0)
    | succ m ih =>
      rcases hkh.eq_or_lt with heq | hgt
      · obtain rfl : k = m.succ := Fin.ext heq
        simpa [stateActionTrans_self, mul_ite, mul_one, mul_zero, eq_comm] using
          sum_ite_pair s a (stateActionTrans P π j s' a' m.succ)
      · have hkm' : k.val ≤ m.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hgt ⊢; omega
        have hjm' : j.val ≤ m.castSucc.val := hjk.trans hkm'
        simp_rw [stateActionTrans_succ P π (hPrev := m.castSucc) (h := m.succ) hkm'
          (Fin.val_succ m), Finset.mul_sum]
        rw [sum_swap_four, stateActionTrans_succ P π hjm' (Fin.val_succ m)]
        refine Finset.sum_congr rfl fun sPrev _ ↦ Finset.sum_congr rfl fun aPrev _ ↦ ?_
        simp_rw [← mul_assoc, ← Finset.sum_mul, ih sPrev aPrev hkm']

/-- One-step backward transition decomposition for `stateActionTrans` when `j.val < h.val`. -/
theorem step_trans_mul_stateActionTrans (P : Fin H → S → A → PMF S) (π : Fin H → S → PMF A)
    {j h : Fin H} (hjh : j.val < h.val) (s' s : S) (a' a : A) :
    ∑ sNext : S, ∑ aNext : A, (P j s' a' sNext).toReal *
        (π ⟨j.val + 1, Nat.lt_of_le_of_lt hjh h.isLt⟩ sNext aNext).toReal *
        stateActionTrans P π ⟨j.val + 1, Nat.lt_of_le_of_lt hjh h.isLt⟩ sNext aNext h s a =
      stateActionTrans P π j s' a' h s a := by
  have h1 : ∀ sNext aNext,
      stateActionTrans P π j s' a' ⟨j.val + 1, Nat.lt_of_le_of_lt hjh h.isLt⟩ sNext aNext =
        (P j s' a' sNext).toReal *
          (π ⟨j.val + 1, Nat.lt_of_le_of_lt hjh h.isLt⟩ sNext aNext).toReal :=
    fun sNext aNext ↦ by
      rw [stateActionTrans_succ P π (hPrev := j) le_rfl rfl]
      simpa [stateActionTrans_self, ite_mul, one_mul, zero_mul] using
        sum_ite_pair s' a' fun s₀ a₀ ↦ (P j s₀ a₀ sNext).toReal *
          (π ⟨j.val + 1, Nat.lt_of_le_of_lt hjh h.isLt⟩ sNext aNext).toReal
  have hchap := stateActionTrans_chapman P π (j := j)
    (k := ⟨j.val + 1, Nat.lt_of_le_of_lt hjh h.isLt⟩) (h := h) (Nat.le_succ j.val) hjh s' s a' a
  simpa only [h1] using hchap

end MultiStepTransitions

end TrajectoryAndOccupancy

/-! ### 5. VI-LCB telescoping regret decomposition and Bellman total variance -/

section RegretAndTotalVariance

/-- **Pointwise pessimism of `offlineValue`**. -/
theorem offlineValue_le_detPolicyV {H : ℕ} {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
    {αVar αLin : ℝ} {P : Fin H → S → A → PMF S}
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat m r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat m r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat m r αVar αLin h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ))
    (j : Fin (H + 1)) (s : S) :
    offlineValue Phat m r αVar αLin j s ≤
      detPolicyV P r (offlinePolicy Phat m r αVar αLin) j s := by
  induction j using Fin.reverseInduction generalizing s with
  | last => simp
  | cast h ih =>
    rw [detPolicyV_castSucc, detPolicyQ_apply]
    refine (hpess h s).trans (add_le_add le_rfl ?_)
    rw [weightMean_def, weightMean_def]
    exact Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih s') ENNReal.toReal_nonneg

/-- **VI-LCB value-gap telescoping bound**:
`⟨d^{π^⋆}_j, V^⋆_j - V̂_j⟩ ≤ 2 ∑_{h ≥ j} ∑_{s, a} d^{π^⋆}_h(s, a) b_h(s, a)`. -/
theorem sum_stateOcc_optV_sub_offlineValue_le_sum_penalty {H : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A]
    {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
    {αVar αLin : ℝ} {P : Fin H → S → A → PMF S} (ρ : PMF S)
    (hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
        weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ) -
        offlineValue Phat m r αVar αLin h.castSucc s ≤
      2 * offlinePenalty Phat m r αVar αLin h s (optDetPolicy P r h s))
    (j : Fin (H + 1)) :
    ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - offlineValue Phat m r αVar αLin j s) ≤
      2 * ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ s : S, ∑ a : A,
          detOcc P ρ (optDetPolicy P r) h s a * offlinePenalty Phat m r αVar αLin h s a := by
  set πstar := optDetPolicy P r
  induction j using Fin.reverseInduction with
  | last =>
    have hfilt : Finset.univ.filter (fun h : Fin H ↦ (Fin.last H).val ≤ h.val) = ∅ := by
      ext h; simp [Nat.not_le_of_lt h.isLt]
    rw [hfilt]; simp
  | cast h ih =>
    have hstep : ∀ s : S,
        optV P r h.castSucc s - offlineValue Phat m r αVar αLin h.castSucc s ≤
          2 * offlinePenalty Phat m r αVar αLin h s (πstar h s) +
            ∑ s' : S, (P h s (πstar h s) s').toReal *
              (optV P r h.succ s' - offlineValue Phat m r αVar αLin h.succ s') := fun s ↦ by
      have hopt : optV P r h.castSucc s = r h s (πstar h s) +
          ∑ s' : S, (P h s (πstar h s) s').toReal * optV P r h.succ s' := by
        rw [← optQ_optDetPolicy_eq_optV P r h s, optQ_apply, weightMean_def]
      have hbell_s := hbell h s; rw [weightMean_def] at hbell_s
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    have hsum_step :
        ∑ s : S, detStateOcc P ρ πstar h.castSucc s *
            (optV P r h.castSucc s - offlineValue Phat m r αVar αLin h.castSucc s) ≤
          2 * (∑ s : S, ∑ a : A,
            detOcc P ρ πstar h s a * offlinePenalty Phat m r αVar αLin h s a) +
            ∑ s' : S, detStateOcc P ρ πstar h.succ s' *
              (optV P r h.succ s' - offlineValue Phat m r αVar αLin h.succ s') := by
      calc ∑ s : S, detStateOcc P ρ πstar h.castSucc s *
              (optV P r h.castSucc s - offlineValue Phat m r αVar αLin h.castSucc s)
          ≤ ∑ s : S, detStateOcc P ρ πstar h.castSucc s *
              (2 * offlinePenalty Phat m r αVar αLin h s (πstar h s) +
                ∑ s' : S, (P h s (πstar h s) s').toReal *
                  (optV P r h.succ s' - offlineValue Phat m r αVar αLin h.succ s')) :=
            Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_left (hstep s) (stateOcc_nonneg P ρ _ h.castSucc s)
        _ = 2 * (∑ s : S, ∑ a : A,
                detOcc P ρ πstar h s a * offlinePenalty Phat m r αVar αLin h s a) +
              ∑ s' : S, detStateOcc P ρ πstar h.succ s' *
                (optV P r h.succ s' - offlineValue Phat m r αVar αLin h.succ s') := by
            simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
            · rw [sum_detOcc_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
            · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [detStateOcc_succ, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hsplit : Finset.univ.filter (fun k : Fin H ↦ h.castSucc.val ≤ k.val) =
        insert h (Finset.univ.filter (fun k : Fin H ↦ h.succ.val ≤ k.val)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add]; linarith

/-- **VI-LCB suboptimality telescoping bound**:
`⟨d^{π^⋆}_j, V^⋆_j - V^{π̂}_j⟩ ≤ 2 ∑_{h ≥ j} ∑_{s, a} d^{π^⋆}_h(s, a) b_h(s, a)`. -/
theorem sum_stateOcc_optV_sub_detPolicyV_le_sum_penalty {H : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A]
    {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
    {αVar αLin : ℝ} {P : Fin H → S → A → PMF S} (ρ : PMF S)
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat m r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat m r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat m r αVar αLin h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ))
    (hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
        weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ) -
        offlineValue Phat m r αVar αLin h.castSucc s ≤
      2 * offlinePenalty Phat m r αVar αLin h s (optDetPolicy P r h s))
    (j : Fin (H + 1)) :
    ∑ s : S, detStateOcc P ρ (optDetPolicy P r) j s *
        (optV P r j s - detPolicyV P r (offlinePolicy Phat m r αVar αLin) j s) ≤
      2 * ∑ h ∈ Finset.univ.filter (fun h : Fin H ↦ j.val ≤ h.val),
        ∑ s : S, ∑ a : A,
          detOcc P ρ (optDetPolicy P r) h s a * offlinePenalty Phat m r αVar αLin h s a := by
  refine (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_
    (stateOcc_nonneg P ρ _ j s)).trans (sum_stateOcc_optV_sub_offlineValue_le_sum_penalty ρ hbell j)
  linarith [offlineValue_le_detPolicyV hpess j s]

/-- **Initial-state VI-LCB suboptimality decomposition**:
`V^{π^⋆}_0(ρ) - V^{π̂}_0(ρ) ≤ 2 ∑_h ∑_{s, a} d^{π^⋆}_h(s, a) b_h(s, a)`. -/
theorem policyVInitial_optDetPolicy_sub_detPolicyV_le_sum_penalty {H : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A]
    {Phat : Fin H → S → A → S → ℝ} {m : Fin H → S → A → ℕ} {r : Fin H → S → A → ℝ}
    {αVar αLin : ℝ} {P : Fin H → S → A → PMF S} (ρ : PMF S)
    (hpess : ∀ (h : Fin H) (s : S), offlineValue Phat m r αVar αLin h.castSucc s ≤
      r h s (offlinePolicy Phat m r αVar αLin h s) +
        weightMean (fun s' ↦ (P h s (offlinePolicy Phat m r αVar αLin h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ))
    (hbell : ∀ (h : Fin H) (s : S), r h s (optDetPolicy P r h s) +
        weightMean (fun s' ↦ (P h s (optDetPolicy P r h s) s').toReal)
          (offlineValue Phat m r αVar αLin h.succ) -
        offlineValue Phat m r αVar αLin h.castSucc s ≤
      2 * offlinePenalty Phat m r αVar αLin h s (optDetPolicy P r h s)) :
    policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
        detPolicyVInitial P r (offlinePolicy Phat m r αVar αLin) ρ ≤
      2 * ∑ h : Fin H, ∑ s : S, ∑ a : A,
        detOcc P ρ (optDetPolicy P r) h s a * offlinePenalty Phat m r αVar αLin h s a := by
  have h0 := sum_stateOcc_optV_sub_detPolicyV_le_sum_penalty ρ hpess hbell 0
  have hfilt : Finset.univ.filter (fun h : Fin H ↦ (0 : Fin (H + 1)).val ≤ h.val) = Finset.univ :=
    by ext h; simp
  rw [hfilt] at h0
  have hval :
      policyVInitial P r (detToMarkovPolicy (optDetPolicy P r)) ρ -
          detPolicyVInitial P r (offlinePolicy Phat m r αVar αLin) ρ =
        ∑ s : S, detStateOcc P ρ (optDetPolicy P r) 0 s *
          (optV P r 0 s - detPolicyV P r (offlinePolicy Phat m r αVar αLin) 0 s) := by
    rw [policyVInitial_def, detPolicyVInitial_eq, weightMean_def, weightMean_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [detStateOcc_zero, ← detPolicyV_optDetPolicy_eq_optV P r 0 s, ← detPolicyV_def]; ring
  rwa [hval]

/-- **Bellman total variance bound** for any deterministic policy `π` with `[0, 1]` rewards:
`∑_h ∑_{s, a} d^π_h(s, a) Var_{P_{h,s,a}}(V^π_{h+1}) ≤ 2 H^2`. -/
theorem sum_occ_mul_weightVariance_detPolicyV_le {H : ℕ} {S A : Type*} [Fintype S] [Fintype A]
    (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (π : Fin H → S → A) (ρ : PMF S) :
    ∑ h : Fin H, ∑ s : S, ∑ a : A,
      detOcc P ρ π h s a *
        weightVariance (fun s' ↦ (P h s a s').toReal) (detPolicyV P r π h.succ) ≤
      2 * (H : ℝ) ^ 2 := by
  set d := detStateOcc P ρ π
  set V := detPolicyV P r π
  have hstep : ∀ h : Fin H,
      ∑ s : S, ∑ a : A, detOcc P ρ π h s a *
          weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ) ≤
        (∑ s' : S, d h.succ s' * V h.succ s' ^ 2) -
          (∑ s : S, d h.castSucc s * V h.castSucc s ^ 2) + 2 * (H : ℝ) := fun h ↦ by
    have hid : ∀ s : S,
        weightVariance (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ) ≤
          (∑ s' : S, (P h s (π h s) s').toReal * V h.succ s' ^ 2) - V h.castSucc s ^ 2 +
            2 * (H : ℝ) := fun s ↦ by
      have hax := sum_mul_sq_sub_eq_weightVariance_add
        (PMF.sum_toReal_eq_one (P h s (π h s))) (V h.succ) 0
      simp only [sub_zero] at hax
      have hbell : V h.castSucc s = r h s (π h s) +
          weightMean (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ) := by
        dsimp only [V]; rw [detPolicyV_castSucc, detPolicyQ_apply]
      have hmean_mem : 0 ≤ weightMean (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ) ∧
          weightMean (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ) ≤ (H : ℝ) - 1 :=
        weightMean_mem_Icc (fun _ ↦ ENNReal.toReal_nonneg)
          (PMF.sum_toReal_eq_one (P h s (π h s))) fun s' ↦ by
          have hm := policyV_mem_Icc P hr (detToMarkovPolicy π) h.succ s'
          have h1 : (1 : ℝ) ≤ (h.succ.val : ℝ) := by
            simp only [Fin.val_succ]; exact_mod_cast Nat.succ_pos h.val
          exact ⟨hm.1, hm.2.trans (by linarith)⟩
      have hsq_eq : -(weightMean (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ) ^ 2) =
          -(V h.castSucc s ^ 2) + 2 * r h s (π h s) *
            weightMean (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ) +
            r h s (π h s) ^ 2 := by rw [hbell]; ring
      nlinarith [(hr h s (π h s)).1, (hr h s (π h s)).2, hmean_mem.1, hmean_mem.2]
    rw [sum_detOcc_mul]
    calc ∑ s : S, d h.castSucc s *
            weightVariance (fun s' ↦ (P h s (π h s) s').toReal) (V h.succ)
        ≤ ∑ s : S, d h.castSucc s * ((∑ s' : S, (P h s (π h s) s').toReal * V h.succ s' ^ 2) -
            V h.castSucc s ^ 2 + 2 * (H : ℝ)) :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hid s) (stateOcc_nonneg P ρ _ h.castSucc s)
      _ = (∑ s' : S, d h.succ s' * V h.succ s' ^ 2) -
            (∑ s : S, d h.castSucc s * V h.castSucc s ^ 2) + 2 * (H : ℝ) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.mul_sum, ← Finset.sum_mul]
          rw [show (∑ s : S, d h.castSucc s) = 1 from
            sum_stateOcc_eq_one P ρ (detToMarkovPolicy π) h.castSucc, one_mul]
          congr 2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
          dsimp only [d]; rw [detStateOcc_succ, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
  let F : Fin (H + 1) → ℝ := fun j ↦ ∑ s : S, d j s * V j s ^ 2
  have htel : ∑ h : Fin H, (F h.succ - F h.castSucc) = F (Fin.last H) - F 0 := by
    rw [Finset.sum_sub_distrib]; linarith [Fin.sum_univ_succ F, Fin.sum_univ_castSucc F]
  have hlast_zero : F (Fin.last H) = 0 := by simp [F, V]
  have hinit_nn : 0 ≤ F 0 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (stateOcc_nonneg P ρ _ 0 s) (sq_nonneg _)
  calc ∑ h : Fin H, ∑ s : S, ∑ a : A, detOcc P ρ π h s a *
        weightVariance (fun s' ↦ (P h s a s').toReal) (V h.succ)
      ≤ ∑ h : Fin H, ((F h.succ - F h.castSucc) + 2 * (H : ℝ)) :=
        Finset.sum_le_sum fun h _ ↦ hstep h
    _ = (F (Fin.last H) - F 0) + (H : ℝ) * (2 * (H : ℝ)) := by
        rw [Finset.sum_add_distrib, htel]; simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (H : ℝ) ^ 2 := by rw [hlast_zero]; nlinarith

/-- **Optimal Bellman total variance bound**:
`∑_h ∑_{s, a} d^{π^⋆}_h(s, a) Var_{P_{h,s,a}}(V^⋆_{h+1}) ≤ 2 H^2`. -/
theorem sum_occ_mul_weightVariance_optV_le {H : ℕ} {S A : Type*}
    [Fintype S] [Fintype A] [Nonempty A]
    (P : Fin H → S → A → PMF S) {r : Fin H → S → A → ℝ}
    (hr : ∀ h s a, 0 ≤ r h s a ∧ r h s a ≤ 1) (ρ : PMF S) :
    ∑ h : Fin H, ∑ s : S, ∑ a : A,
      detOcc P ρ (optDetPolicy P r) h s a *
        weightVariance (fun s' ↦ (P h s a s').toReal) (optV P r h.succ) ≤
      2 * (H : ℝ) ^ 2 := by
  have hsub := sum_occ_mul_weightVariance_detPolicyV_le P hr (optDetPolicy P r) ρ
  have hfun : ∀ h : Fin H, detPolicyV P r (optDetPolicy P r) h.succ = optV P r h.succ :=
    fun h ↦ funext (detPolicyV_optDetPolicy_eq_optV P r h.succ)
  simpa only [hfun] using hsub

end RegretAndTotalVariance

end Papers.arxiv_2304_07278
