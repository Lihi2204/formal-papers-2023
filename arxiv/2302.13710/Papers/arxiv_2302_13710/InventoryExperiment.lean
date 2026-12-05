module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Shuai Ma, "Global Algorithms for
   Mean-Variance Optimization in Markov Decision Processes", arXiv:2302.13710 (v1),
   https://arxiv.org/abs/2302.13710. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13710.MeanVarianceMDP

import Papers.arxiv_2302_13710.PolicyDominance
import Papers.arxiv_2302_13710.Sensitivity

/-!
# Multi-Period Binomial Inventory Control Mean-Variance MDP (Xia–Ma, arXiv:2302.13710, Section 4)

Formalization of the multi-period inventory control experiment from Section 4
(`\label{section_experiment}`, lines 959–1150) of Li Xia and Shuai Ma,
*"Global Algorithms for Mean-Variance Optimization in Markov Decision Processes"*
(`arXiv:2302.13710`, `Global_MV_MDP_v12.tex`):

1. **Multi-period binomial inventory control MDP:** state space `Fin (C + 1)`, fixed action space
   `Fin (C + 1)` with clamped order `inventoryOrder`, next-period inventory state
   `inventoryNextState`, binomial demand transition kernel `inventoryKernel` built from
   `ProbabilityTheory.binomial C p`, unconditional `IsMDPTransitionKernel`, Doeblin minorization at
   state `0` (`pow_le_inventoryKernel_zero`, `inventoryKernel_pos_zero`), unichainness
   (`isUnichainMDP_inventoryKernel`) and closed-class aperiodicity / time-marginal mean-variance
   convergence under `0 < (p : ℝ)`, and expected one-step reward `inventoryReward` with explicit
   finite-sum expansion via `ProbabilityTheory.integral_binomial`.
2. **State-dependent admissible policy space and clamping invariance:** subtype
   `InventoryAdmissiblePolicy C` of policies satisfying `∀ s, (d s).1 ≤ C - s.1`, exact
   cardinality `(C + 1)!` (`fintype_card_inventoryAdmissiblePolicy`), and invariance of transition
   matrices, steady-state means, steady-state variances, combined objectives, and `mvOptVal` under
   order clamping `inventoryClamp`.
3. **Default numerical instance and reward scaling invariance:** default instance
   `(C = 4, p = 3/5, b = 1, h = 7/10, l = 29/10, β = 10)` with
   `isUnichainMDP_inventoryDefaultKernel`, `card_inventoryDefaultAdmissiblePolicies` (`5! = 120`),
   exact Algorithm 1-Plus global optimality certification (`mvOptVal_inventoryDefault_eq` and
   `inventoryDefault_optPolicy_witness` for `inventoryDefaultOptPolicy = ![2, 0, 2, 1, 0]`), and
   supplementary reward scaling invariance under `r' = k * r` and `β' = β / k` (`0 < k`) for
   arbitrary finite unichain MDPs.

## Main declarations

* **Inventory transition kernel, unichainness, and aperiodicity:**
  `Papers.arxiv_2302_13710.inventoryOrder`,
  `Papers.arxiv_2302_13710.inventoryNextState`,
  `Papers.arxiv_2302_13710.inventoryKernel`,
  `Papers.arxiv_2302_13710.isMDPTransitionKernel_inventoryKernel`,
  `Papers.arxiv_2302_13710.pow_le_inventoryKernel_zero`,
  `Papers.arxiv_2302_13710.inventoryKernel_pos_zero`,
  `Papers.arxiv_2302_13710.isUnichainMDP_inventoryKernel`,
  `Papers.arxiv_2302_13710.not_isUnichainMDP_inventoryKernel_zero`,
  `Papers.arxiv_2302_13710.pow_le_inventory_pow_zero`,
  `Papers.arxiv_2302_13710.zero_mem_uniqueClosedClass_inventoryKernel`,
  `Papers.arxiv_2302_13710.isAperiodic_inventoryKernel_closedClass`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvMean_inventoryKernel`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvVar_inventoryKernel`.
* **Expected one-step inventory reward:**
  `Papers.arxiv_2302_13710.inventoryReward`,
  `Papers.arxiv_2302_13710.inventoryReward_eq_sum`,
  `Papers.arxiv_2302_13710.inventoryReward_nonpos`,
  `Papers.arxiv_2302_13710.mvMean_inventoryReward_nonpos`.
* **Admissible policy space cardinality and clamping invariance:**
  `Papers.arxiv_2302_13710.InventoryAdmissiblePolicy`,
  `Papers.arxiv_2302_13710.inventoryAdmissiblePolicyEquiv`,
  `Papers.arxiv_2302_13710.fintype_card_inventoryAdmissiblePolicy`,
  `Papers.arxiv_2302_13710.inventoryClamp`,
  `Papers.arxiv_2302_13710.mdpPolicyTransitionMatrix_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvMean_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvVar_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvGenObj_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvObj_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvOptVal_inventory_eq_min_admissible`,
  `Papers.arxiv_2302_13710.isLeast_mvObj_inventoryAdmissible`.
* **Default numerical instance and reward scaling invariance:**
  `Papers.arxiv_2302_13710.inventoryDefaultP`,
  `Papers.arxiv_2302_13710.inventoryDefaultKernel`,
  `Papers.arxiv_2302_13710.inventoryDefaultReward`,
  `Papers.arxiv_2302_13710.isUnichainMDP_inventoryDefaultKernel`,
  `Papers.arxiv_2302_13710.card_inventoryDefaultAdmissiblePolicies`,
  `Papers.arxiv_2302_13710.inventoryDefault_witness`,
  `Papers.arxiv_2302_13710.inventoryDefaultOptPolicy`,
  `Papers.arxiv_2302_13710.mvOptVal_inventoryDefault_eq`,
  `Papers.arxiv_2302_13710.inventoryDefault_optPolicy_witness`,
  `Papers.arxiv_2302_13710.mvStochMean_const_mul`,
  `Papers.arxiv_2302_13710.mvMean_const_mul`,
  `Papers.arxiv_2302_13710.mvStochVar_const_mul`,
  `Papers.arxiv_2302_13710.mvVar_const_mul`,
  `Papers.arxiv_2302_13710.mvStochObj_div_const_mul`,
  `Papers.arxiv_2302_13710.mvObj_div_const_mul`,
  `Papers.arxiv_2302_13710.mvOptVal_div_const_mul`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_div_const_mul`.

## Source correspondence

Corresponds to `Global_MV_MDP_v12.tex`, Section 4
(`\label{section_experiment}`, lines 959–1150):

* Lines 963–976 (binomial inventory control MDP model, transition dynamics, one-step expected cost,
  and default parameters): `Papers.arxiv_2302_13710.inventoryOrder`,
  `Papers.arxiv_2302_13710.inventoryNextState`,
  `Papers.arxiv_2302_13710.inventoryKernel`,
  `Papers.arxiv_2302_13710.isMDPTransitionKernel_inventoryKernel`,
  `Papers.arxiv_2302_13710.pow_le_inventoryKernel_zero`,
  `Papers.arxiv_2302_13710.inventoryKernel_pos_zero`,
  `Papers.arxiv_2302_13710.isUnichainMDP_inventoryKernel`,
  `Papers.arxiv_2302_13710.zero_mem_uniqueClosedClass_inventoryKernel`,
  `Papers.arxiv_2302_13710.isAperiodic_inventoryKernel_closedClass`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvMean_inventoryKernel`,
  `Papers.arxiv_2302_13710.tendsto_timeMarginal_mvVar_inventoryKernel`,
  `Papers.arxiv_2302_13710.inventoryReward`,
  `Papers.arxiv_2302_13710.inventoryReward_eq_sum`,
  `Papers.arxiv_2302_13710.inventoryReward_nonpos`,
  `Papers.arxiv_2302_13710.mvMean_inventoryReward_nonpos`,
  `Papers.arxiv_2302_13710.inventoryDefaultP`,
  `Papers.arxiv_2302_13710.inventoryDefaultKernel`,
  `Papers.arxiv_2302_13710.inventoryDefaultReward`,
  `Papers.arxiv_2302_13710.isUnichainMDP_inventoryDefaultKernel`,
  `Papers.arxiv_2302_13710.inventoryDefault_witness`.
* Lines 983–984 (state-dependent admissible policy space `|\mathcal{D}| = (C + 1)!`):
  `Papers.arxiv_2302_13710.InventoryAdmissiblePolicy`,
  `Papers.arxiv_2302_13710.fintype_card_inventoryAdmissiblePolicy`,
  `Papers.arxiv_2302_13710.inventoryClamp`,
  `Papers.arxiv_2302_13710.mvMean_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvVar_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvObj_inventoryClamp`,
  `Papers.arxiv_2302_13710.mvOptVal_inventory_eq_min_admissible`,
  `Papers.arxiv_2302_13710.isLeast_mvObj_inventoryAdmissible`,
  `Papers.arxiv_2302_13710.card_inventoryDefaultAdmissiblePolicies`.
* Lines 1048–1052 (default `C = 4` optimal policy numerical values `η* ≈ 4.500`, `y* ≈ -3.891`,
  and exact global optimality):
  `Papers.arxiv_2302_13710.inventoryDefaultOptPolicy`,
  `Papers.arxiv_2302_13710.mvOptVal_inventoryDefault_eq`,
  `Papers.arxiv_2302_13710.inventoryDefault_optPolicy_witness`.
* Reward scaling invariance (`r' = k r`, `β' k = β` for `0 < k`):
  `Papers.arxiv_2302_13710.mvStochMean_const_mul`,
  `Papers.arxiv_2302_13710.mvMean_const_mul`,
  `Papers.arxiv_2302_13710.mvStochVar_const_mul`,
  `Papers.arxiv_2302_13710.mvVar_const_mul`,
  `Papers.arxiv_2302_13710.mvStochObj_div_const_mul`,
  `Papers.arxiv_2302_13710.mvObj_div_const_mul`,
  `Papers.arxiv_2302_13710.mvOptVal_div_const_mul`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_div_const_mul`.

## Scope and precision notes

* **State-dependent action space embedding (lines 965–967):** The paper specifies state-dependent
  admissible orders `A(s) = {0, ..., C - s}`, whereas the general unichain MDP framework of
  Sections 2–3 (`Papers/arxiv_2302_13710/MeanVarianceMDP.lean`) uses a fixed finite action space
  `A`. We embed the model onto `Fin (C + 1) → Fin (C + 1) → Fin (C + 1) → ℝ` by clamping orders
  via `inventoryOrder C s a := min a.1 (C - s.1)` and prove that clamping preserves the policy
  transition matrix, steady-state mean and variance, and `mvOptVal`.
* **Demand positivity for unichainness (lines 967–970):** The source describes `ξ_t ~ B(C, p)`
  without explicitly stating `p > 0`. When `p = 0` and `C ≥ 1`, demand vanishes almost surely and
  the zero-order policy fixes every state (`not_isUnichainMDP_inventoryKernel_zero`), so
  unichainness and closed-class aperiodicity hold under `0 < (p : ℝ)`.
* **Supplementary reward-scaling invariance (`RewardScaling`):** The theorems in section
  `RewardScaling` (`mvStochMean_const_mul` through `mvPseudoOptVal_div_const_mul`) formalize
  general reward-scaling invariance under `r' = k r` and `β' = β / k` (`0 < k`).
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ProbabilityTheory Topology

/-! ### 1. Multi-Period Binomial Inventory Control MDP -/

section InventoryModel

/-- Effective order quantity `min a (C - s)` clamping action `a` to the available storage
capacity `C - s` at inventory level `s`. -/
def inventoryOrder (C : ℕ) (s a : Fin (C + 1)) : ℕ :=
  min a.1 (C - s.1)

lemma inventoryOrder_def (C : ℕ) (s a : Fin (C + 1)) :
    inventoryOrder C s a = min a.1 (C - s.1) := rfl

/-- Effective order `inventoryOrder C s a` never exceeds the raw action `a.1`. -/
lemma inventoryOrder_le_val (C : ℕ) (s a : Fin (C + 1)) :
    inventoryOrder C s a ≤ a.1 :=
  min_le_left _ _

/-- Effective order `inventoryOrder C s a` never exceeds remaining capacity `C - s.1`. -/
lemma inventoryOrder_le_sub (C : ℕ) (s a : Fin (C + 1)) :
    inventoryOrder C s a ≤ C - s.1 :=
  min_le_right _ _

/-- Post-order stock `s.1 + inventoryOrder C s a` never exceeds capacity `C`. -/
lemma add_inventoryOrder_le (C : ℕ) (s a : Fin (C + 1)) :
    s.1 + inventoryOrder C s a ≤ C := by
  have hs : s.1 ≤ C := Nat.le_of_lt_succ s.isLt
  have ho : inventoryOrder C s a ≤ C - s.1 := inventoryOrder_le_sub C s a
  omega

/-- Effective order `inventoryOrder C s a` fits strictly within `Fin (C + 1)`. -/
lemma inventoryOrder_lt (C : ℕ) (s a : Fin (C + 1)) :
    inventoryOrder C s a < C + 1 := by
  have h := add_inventoryOrder_le C s a
  omega

/-- On admissible orders `a.1 ≤ C - s.1`, clamping leaves `a.1` unchanged. -/
lemma inventoryOrder_eq_of_le {C : ℕ} {s a : Fin (C + 1)} (h : a.1 ≤ C - s.1) :
    inventoryOrder C s a = a.1 :=
  min_eq_left h

@[simp, grind =]
lemma inventoryOrder_clamp (C : ℕ) (s a : Fin (C + 1)) :
    inventoryOrder C s ⟨inventoryOrder C s a, inventoryOrder_lt C s a⟩ = inventoryOrder C s a :=
  min_eq_left (inventoryOrder_le_sub C s a)

/-- Next-period inventory level `[s + order - ξ]^+` after binomial demand `ξ : ℕ`, valued in
`Fin (C + 1)`. -/
def inventoryNextState (C : ℕ) (s a : Fin (C + 1)) (ξ : ℕ) : Fin (C + 1) :=
  ⟨s.1 + inventoryOrder C s a - ξ, by
    have hle := add_inventoryOrder_le C s a
    omega⟩

lemma inventoryNextState_def (C : ℕ) (s a : Fin (C + 1)) (ξ : ℕ) :
    inventoryNextState C s a ξ =
      ⟨s.1 + inventoryOrder C s a - ξ, by
        have hle := add_inventoryOrder_le C s a
        omega⟩ := rfl

@[simp, grind =]
lemma inventoryNextState_val (C : ℕ) (s a : Fin (C + 1)) (ξ : ℕ) :
    (inventoryNextState C s a ξ).1 = s.1 + inventoryOrder C s a - ξ := rfl

/-- Any demand `ξ ≥ C` depletes the next inventory level to `0`. -/
lemma inventoryNextState_eq_zero_of_le {C : ℕ} (s a : Fin (C + 1)) {ξ : ℕ} (hξ : C ≤ ξ) :
    inventoryNextState C s a ξ = 0 := by
  apply Fin.ext
  have hle := add_inventoryOrder_le C s a
  rw [inventoryNextState_val, Fin.val_zero]
  omega

@[simp, grind =]
lemma inventoryNextState_self (C : ℕ) (s a : Fin (C + 1)) :
    inventoryNextState C s a C = 0 :=
  inventoryNextState_eq_zero_of_le s a le_rfl

@[simp, grind =]
lemma inventoryNextState_clamp (C : ℕ) (s a : Fin (C + 1)) (ξ : ℕ) :
    inventoryNextState C s ⟨inventoryOrder C s a, inventoryOrder_lt C s a⟩ ξ =
      inventoryNextState C s a ξ := by
  apply Fin.ext
  simp only [inventoryNextState_val, inventoryOrder_clamp]

/-- Transition kernel of the capacity-`C` multi-period inventory control MDP under `Bin(C, p)`
demand. -/
noncomputable def inventoryKernel (C : ℕ) (p : unitInterval) :
    Fin (C + 1) → Fin (C + 1) → Fin (C + 1) → ℝ :=
  fun s a s' ↦
    ∑ ξ ∈ Finset.Iic C,
      if inventoryNextState C s a ξ = s' then (binomial C p).real {ξ} else 0

lemma inventoryKernel_def (C : ℕ) (p : unitInterval) :
    inventoryKernel C p = fun s a s' ↦
      ∑ ξ ∈ Finset.Iic C,
        if inventoryNextState C s a ξ = s' then (binomial C p).real {ξ} else 0 := rfl

@[simp, grind =]
lemma inventoryKernel_apply (C : ℕ) (p : unitInterval) (s a s' : Fin (C + 1)) :
    inventoryKernel C p s a s' =
      ∑ ξ ∈ Finset.Iic C,
        if inventoryNextState C s a ξ = s' then (binomial C p).real {ξ} else 0 := rfl

/-- Clamping an action `a` leaves `inventoryKernel C p s a s'` unchanged. -/
lemma inventoryKernel_clamp (C : ℕ) (p : unitInterval) (s a s' : Fin (C + 1)) :
    inventoryKernel C p s ⟨inventoryOrder C s a, inventoryOrder_lt C s a⟩ s' =
      inventoryKernel C p s a s' := by
  simp only [inventoryKernel_apply, inventoryNextState_clamp]

private lemma sum_Iic_binomial_real (C : ℕ) (p : unitInterval) :
    ∑ ξ ∈ Finset.Iic C, (binomial C p).real {ξ} = 1 := by
  simp_rw [binomial_real_singleton]
  rw [← Nat.range_succ_eq_Iic]
  have hpow := (add_pow (p : ℝ) (1 - (p : ℝ)) C).symm
  rw [add_sub_cancel, one_pow] at hpow
  refine (Finset.sum_congr rfl fun ξ _ ↦ ?_).trans hpow
  ring

/-- For every capacity `C : ℕ` and success probability `p : unitInterval`, `inventoryKernel C p` is
a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_inventoryKernel (C : ℕ) (p : unitInterval) :
    IsMDPTransitionKernel (inventoryKernel C p) := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [inventoryKernel_apply]
    refine Finset.sum_nonneg fun ξ _ ↦ ?_
    split_ifs
    · exact measureReal_nonneg
    · exact le_rfl
  · calc ∑ s' : Fin (C + 1), inventoryKernel C p s a s'
        = ∑ ξ ∈ Finset.Iic C, ∑ s' : Fin (C + 1),
            (if inventoryNextState C s a ξ = s' then (binomial C p).real {ξ} else 0) := by
          simp_rw [inventoryKernel_apply]
          exact Finset.sum_comm
      _ = ∑ ξ ∈ Finset.Iic C, (binomial C p).real {ξ} :=
          Finset.sum_congr rfl fun ξ _ ↦ by simp
      _ = 1 := sum_Iic_binomial_real C p

/-- One-step Doeblin minorization bound `(p : ℝ) ^ C ≤ inventoryKernel C p s a 0` at the zero
inventory level `0`. -/
theorem pow_le_inventoryKernel_zero (C : ℕ) (p : unitInterval) (s a : Fin (C + 1)) :
    (p : ℝ) ^ C ≤ inventoryKernel C p s a 0 := by
  rw [inventoryKernel_apply]
  calc (p : ℝ) ^ C
      = if inventoryNextState C s a C = 0 then (binomial C p).real {C} else 0 := by
        simp [inventoryNextState_self, binomial_real_self]
    _ ≤ ∑ ξ ∈ Finset.Iic C,
          if inventoryNextState C s a ξ = 0 then (binomial C p).real {ξ} else 0 :=
        Finset.single_le_sum (f := fun ξ ↦
            if inventoryNextState C s a ξ = 0 then (binomial C p).real {ξ} else 0)
          (fun ξ _ ↦ by split_ifs; exacts [measureReal_nonneg, le_rfl])
          (Finset.mem_Iic.mpr le_rfl)

/-- Strict positivity of transitioning to state `0` in one step under `0 < (p : ℝ)`. -/
theorem inventoryKernel_pos_zero {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (s a : Fin (C + 1)) :
    0 < inventoryKernel C p s a 0 :=
  (pow_pos hp C).trans_le (pow_le_inventoryKernel_zero C p s a)

/-- When `0 < (p : ℝ)`, the inventory control transition kernel `inventoryKernel C p` defines a
unichain MDP for every capacity `C : ℕ`. -/
theorem isUnichainMDP_inventoryKernel {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ)) :
    IsUnichainMDP (inventoryKernel C p) := by
  rw [isUnichainMDP_iff]
  refine ⟨isMDPTransitionKernel_inventoryKernel C p, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_inventoryKernel C p) (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  exact inventoryKernel_pos_zero hp x (d x)

/-- Sharpness witness for `0 < (p : ℝ)`: at `C = 1` and `p = 0`, `inventoryKernel 1 0` is not
unichain because the zero-order policy fixes every state. -/
theorem not_isUnichainMDP_inventoryKernel_zero :
    Nontrivial (Fin 2) ∧ ¬ IsUnichainMDP (inventoryKernel 1 0) := by
  refine ⟨inferInstance, fun hU ↦ ?_⟩
  have hPd := hU.isUnichain_deterministic (fun _ : Fin 2 ↦ 0)
  have hId : mdpPolicyTransitionMatrix (inventoryKernel 1 0)
      (deterministicPolicyMatrix (fun _ : Fin 2 ↦ (0 : Fin 2))) = 1 := by
    ext i j
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, inventoryKernel_apply,
      Matrix.one_apply]
    have hIic : (Finset.Iic 1 : Finset ℕ) = {0, 1} := by decide
    rw [hIic, Finset.sum_pair (by decide)]
    have h0 : inventoryNextState 1 i 0 0 = i := by
      apply Fin.ext
      simp [inventoryNextState_val, inventoryOrder_def]
    have hbin0 : (binomial 1 (0 : unitInterval)).real {0} = 1 := by
      rw [binomial_real_zero]
      simp
    have hbin1 : (binomial 1 (0 : unitInterval)).real {1} = 0 := by
      rw [binomial_real_self]
      simp
    rw [h0, hbin0, hbin1]
    split_ifs <;> simp
  rw [hId] at hPd
  exact Matrix.not_isUnichain_one_fin_two.2 hPd

/-- Multi-step Doeblin minorization `(p : ℝ) ^ C ≤ (P^d)^k s 0` for all `k ≥ 1` and any
deterministic policy `d`. -/
theorem pow_le_inventory_pow_zero (C : ℕ) (p : unitInterval)
    (d : Fin (C + 1) → Fin (C + 1)) (s : Fin (C + 1)) {k : ℕ} (hk : 1 ≤ k) :
    (p : ℝ) ^ C ≤
      ((mdpPolicyTransitionMatrix (inventoryKernel C p)
        (deterministicPolicyMatrix d)) ^ k) s 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let P := mdpPolicyTransitionMatrix (inventoryKernel C p) (deterministicPolicyMatrix d)
  have hStoch : IsStochasticMatrix P := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_inventoryKernel C p) (isStochasticMatrix_deterministicPolicyMatrix d)
  have hPow : IsStochasticMatrix (P ^ m) := hStoch.pow m
  rw [pow_succ, Matrix.mul_apply]
  calc (p : ℝ) ^ C
      = (∑ u : Fin (C + 1), (P ^ m) s u) * (p : ℝ) ^ C := by
        rw [hPow.row_sum s, one_mul]
    _ = ∑ u : Fin (C + 1), (P ^ m) s u * (p : ℝ) ^ C := Finset.sum_mul _ _ _
    _ ≤ ∑ u : Fin (C + 1), (P ^ m) s u * P u 0 := by
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hPow.nonneg s u)
        have hPu : P u 0 = inventoryKernel C p u (d u) 0 :=
          mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ _ _ _
        rw [hPu]
        exact pow_le_inventoryKernel_zero C p u (d u)

/-- Under `0 < (p : ℝ)`, state `0` belongs to the unique closed communicating class of every
deterministic policy `d`. -/
theorem zero_mem_uniqueClosedClass_inventoryKernel {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (d : Fin (C + 1) → Fin (C + 1)) :
    (0 : Fin (C + 1)) ∈
      ((isUnichainMDP_inventoryKernel hp).isUnichain_deterministic d).uniqueClosedClass := by
  let hPd := (isUnichainMDP_inventoryKernel hp).isUnichain_deterministic d
  obtain ⟨y, hy⟩ := hPd.uniqueClosedClass_spec.1
  have hy_mem : y ∈ hPd.uniqueClosedClass := by
    rw [hy]
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  by_contra h0
  have hzero := hPd.eq_zero_of_mem_of_notMem hy_mem h0
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hzero
  linarith [inventoryKernel_pos_zero hp y (d y)]

/-- Closed-class aperiodicity of `inventoryKernel C p` for `0 < (p : ℝ)`: for every deterministic
policy `d` and every `x` in its unique closed communicating class, `(P^d)^k x x > 0` for all
sufficiently large `k`. -/
theorem isAperiodic_inventoryKernel_closedClass {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (d : Fin (C + 1) → Fin (C + 1)) :
    let hPd := (isUnichainMDP_inventoryKernel hp).isUnichain_deterministic d
    ∀ x ∈ hPd.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      0 < ((mdpPolicyTransitionMatrix (inventoryKernel C p)
        (deterministicPolicyMatrix d)) ^ k) x x := by
  intro hPd x hx
  obtain ⟨m, hm⟩ := hPd.forall_pow_pos_of_mem_uniqueClosedClass 0 hx
  refine ⟨m + 1, fun k hk ↦ ?_⟩
  rw [show k = (k - m) + m by omega]
  have hpos_x0 :
      0 < ((mdpPolicyTransitionMatrix (inventoryKernel C p)
        (deterministicPolicyMatrix d)) ^ (k - m)) x 0 :=
    (pow_pos hp C).trans_le (pow_le_inventory_pow_zero C p d x (by omega))
  exact Matrix.pow_apply_add_pos_of_pos hPd.isStochasticMatrix.nonneg hpos_x0 hm

/-- Time-marginal expected reward convergence `𝔼_ν[r(X_t, d(X_t))] → mvMean` for any initial
distribution `ν` and deterministic policy `d` under `0 < (p : ℝ)`. -/
theorem tendsto_timeMarginal_mvMean_inventoryKernel {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (r : Fin (C + 1) → Fin (C + 1) → ℝ) (d : Fin (C + 1) → Fin (C + 1))
    {ν : Fin (C + 1) → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦
      (ν ᵥ* (mdpPolicyTransitionMatrix (inventoryKernel C p)
        (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ fun j ↦ r j (d j))
      atTop (𝓝 (mvMean (isUnichainMDP_inventoryKernel hp) r d)) :=
  tendsto_timeMarginal_mvMean_of_isAperiodic_on_closedClass (isUnichainMDP_inventoryKernel hp) r d
    (isAperiodic_inventoryKernel_closedClass hp d) hν

/-- Time-marginal reward variance convergence `Var_ν[r(X_t, d(X_t))] → mvVar` for any initial
distribution `ν` and deterministic policy `d` under `0 < (p : ℝ)`. -/
theorem tendsto_timeMarginal_mvVar_inventoryKernel {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (r : Fin (C + 1) → Fin (C + 1) → ℝ) (d : Fin (C + 1) → Fin (C + 1))
    {ν : Fin (C + 1) → ℝ} (hν : IsProbDist ν) :
    Tendsto (fun t : ℕ ↦ ∑ j : Fin (C + 1),
      (ν ᵥ* (mdpPolicyTransitionMatrix (inventoryKernel C p)
        (deterministicPolicyMatrix d)) ^ t) j *
        (r j (d j) -
          (ν ᵥ* (mdpPolicyTransitionMatrix (inventoryKernel C p)
            (deterministicPolicyMatrix d)) ^ t) ⬝ᵥ fun j ↦ r j (d j)) ^ 2)
      atTop (𝓝 (mvVar (isUnichainMDP_inventoryKernel hp) r d)) :=
  tendsto_timeMarginal_mvVar_of_isAperiodic_on_closedClass (isUnichainMDP_inventoryKernel hp) r d
    (isAperiodic_inventoryKernel_closedClass hp d) hν

/-- Expected one-step inventory control reward
`r(s, a) = -𝔼[b * order + h * s' + l * [ξ - (s + order)]^+]` under `Bin(C, p)` demand. -/
noncomputable def inventoryReward (C : ℕ) (p : unitInterval) (b h l : ℝ)
    (s a : Fin (C + 1)) : ℝ :=
  -∫ ξ : ℕ, (b * (inventoryOrder C s a : ℝ) +
    h * ((inventoryNextState C s a ξ).1 : ℝ) +
    l * max ((ξ : ℝ) - ((s.1 + inventoryOrder C s a : ℕ) : ℝ)) 0)
    ∂(binomial C p)

lemma inventoryReward_def (C : ℕ) (p : unitInterval) (b h l : ℝ) (s a : Fin (C + 1)) :
    inventoryReward C p b h l s a =
      -∫ ξ : ℕ, (b * (inventoryOrder C s a : ℝ) +
        h * ((inventoryNextState C s a ξ).1 : ℝ) +
        l * max ((ξ : ℝ) - ((s.1 + inventoryOrder C s a : ℕ) : ℝ)) 0)
        ∂(binomial C p) := rfl

/-- Explicit finite-sum expansion of `inventoryReward` over `Finset.Iic C`. -/
theorem inventoryReward_eq_sum (C : ℕ) (p : unitInterval) (b h l : ℝ) (s a : Fin (C + 1)) :
    inventoryReward C p b h l s a =
      -∑ ξ ∈ Finset.Iic C,
        ((C.choose ξ : ℝ) * (p : ℝ) ^ ξ * (1 - (p : ℝ)) ^ (C - ξ)) *
          (b * (inventoryOrder C s a : ℝ) +
            h * ((inventoryNextState C s a ξ).1 : ℝ) +
            l * max ((ξ : ℝ) - ((s.1 + inventoryOrder C s a : ℕ) : ℝ)) 0) := by
  rw [inventoryReward_def, integral_binomial]
  simp only [smul_eq_mul]

@[simp, grind =]
lemma inventoryReward_clamp (C : ℕ) (p : unitInterval) (b h l : ℝ) (s a : Fin (C + 1)) :
    inventoryReward C p b h l s ⟨inventoryOrder C s a, inventoryOrder_lt C s a⟩ =
      inventoryReward C p b h l s a := by
  simp only [inventoryReward_def, inventoryOrder_clamp, inventoryNextState_clamp]

/-- For nonnegative ordering, holding, and shortage unit costs `b, h, l ≥ 0`, every expected
one-step inventory reward is nonpositive. -/
theorem inventoryReward_nonpos {C : ℕ} (p : unitInterval) {b h l : ℝ} (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hl : 0 ≤ l) (s a : Fin (C + 1)) :
    inventoryReward C p b h l s a ≤ 0 := by
  rw [inventoryReward_eq_sum, neg_nonpos]
  refine Finset.sum_nonneg fun ξ _ ↦ mul_nonneg ?_ ?_
  · rw [← binomial_real_singleton]
    exact measureReal_nonneg
  · exact add_nonneg
      (add_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (mul_nonneg hh (Nat.cast_nonneg _)))
      (mul_nonneg hl (le_max_right _ _))

/-- For `0 < (p : ℝ)` and nonnegative unit costs `b, h, l ≥ 0`, every deterministic policy has
nonpositive steady-state average reward `mvMean ≤ 0`. -/
theorem mvMean_inventoryReward_nonpos {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    {b h l : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hl : 0 ≤ l) (d : Fin (C + 1) → Fin (C + 1)) :
    mvMean (isUnichainMDP_inventoryKernel hp) (inventoryReward C p b h l) d ≤ 0 := by
  let hU := isUnichainMDP_inventoryKernel (C := C) hp
  rw [mvMean_eq_sum]
  exact Finset.sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos
    ((isProbDist_policyStationary (hU.isUnichain_deterministic d)).nonneg s)
    (inventoryReward_nonpos p hb hh hl s (d s))

end InventoryModel

/-! ### 2. Admissible Policy Space Cardinality and Clamping Invariance -/

section AdmissiblePolicies

/-- Deterministic stationary policies respecting the state-dependent order constraint
`d(s) ≤ C - s` at every inventory level `s : Fin (C + 1)`. -/
abbrev InventoryAdmissiblePolicy (C : ℕ) : Type :=
  {d : Fin (C + 1) → Fin (C + 1) // ∀ s, (d s).1 ≤ C - s.1}

/-- The zero-order policy certifies nonemptiness of `InventoryAdmissiblePolicy C`. -/
scoped instance instNonemptyInventoryAdmissiblePolicy (C : ℕ) :
    Nonempty (InventoryAdmissiblePolicy C) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩⟩

/-- Explicit bijection between state-dependent admissible policies `InventoryAdmissiblePolicy C`
and dependent tuples `∀ s : Fin (C + 1), Fin (C - s.1 + 1)`. -/
def inventoryAdmissiblePolicyEquiv (C : ℕ) :
    InventoryAdmissiblePolicy C ≃ ∀ s : Fin (C + 1), Fin (C - s.1 + 1) where
  toFun d s := ⟨(d.1 s).1, Nat.lt_succ_of_le (d.2 s)⟩
  invFun f := ⟨fun s ↦ ⟨(f s).1, by have := (f s).isLt; omega⟩,
    fun s ↦ Nat.le_of_lt_succ (f s).isLt⟩
  left_inv d := by ext s; rfl
  right_inv f := by ext s; rfl

@[simp, grind =]
lemma inventoryAdmissiblePolicyEquiv_apply (C : ℕ) (d : InventoryAdmissiblePolicy C)
    (s : Fin (C + 1)) :
    inventoryAdmissiblePolicyEquiv C d s = ⟨(d.1 s).1, Nat.lt_succ_of_le (d.2 s)⟩ := rfl

@[simp, grind =]
lemma inventoryAdmissiblePolicyEquiv_symm_apply (C : ℕ)
    (f : ∀ s : Fin (C + 1), Fin (C - s.1 + 1)) (s : Fin (C + 1)) :
    ((inventoryAdmissiblePolicyEquiv C).symm f).1 s =
      ⟨(f s).1, by have := (f s).isLt; omega⟩ := rfl

/-- Exact cardinality `|𝒟| = (C + 1)!` of the state-dependent admissible policy space. -/
theorem fintype_card_inventoryAdmissiblePolicy (C : ℕ) :
    Fintype.card {d : Fin (C + 1) → Fin (C + 1) // ∀ s, (d s).1 ≤ C - s.1} =
      Nat.factorial (C + 1) := by
  rw [Fintype.card_congr (inventoryAdmissiblePolicyEquiv C), Fintype.card_pi]
  simp_rw [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ C - k + 1) (C + 1)]
  have hconv : (∏ k ∈ Finset.range (C + 1), (C - k + 1)) =
      ∏ k ∈ Finset.range (C + 1), ((C + 1) - 1 - k + 1) :=
    Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hconv, Finset.prod_range_reflect (fun k ↦ k + 1) (C + 1),
    Finset.prod_range_add_one_eq_factorial]

/-- Clamping an arbitrary policy `d : Fin (C + 1) → Fin (C + 1)` to an admissible policy via
`s ↦ min (d s) (C - s)`. -/
def inventoryClamp {C : ℕ} (d : Fin (C + 1) → Fin (C + 1)) :
    InventoryAdmissiblePolicy C :=
  ⟨fun s ↦ ⟨inventoryOrder C s (d s), inventoryOrder_lt C s (d s)⟩,
    fun s ↦ inventoryOrder_le_sub C s (d s)⟩

lemma inventoryClamp_def {C : ℕ} (d : Fin (C + 1) → Fin (C + 1)) :
    inventoryClamp d =
      ⟨fun s ↦ ⟨inventoryOrder C s (d s), inventoryOrder_lt C s (d s)⟩,
        fun s ↦ inventoryOrder_le_sub C s (d s)⟩ := rfl

@[simp, grind =]
lemma inventoryClamp_apply {C : ℕ} (d : Fin (C + 1) → Fin (C + 1)) (s : Fin (C + 1)) :
    (inventoryClamp d).1 s = ⟨inventoryOrder C s (d s), inventoryOrder_lt C s (d s)⟩ := rfl

/-- Clamping an already admissible policy returns the same policy. -/
lemma inventoryClamp_eq_self {C : ℕ} (d : InventoryAdmissiblePolicy C) :
    inventoryClamp d.1 = d :=
  Subtype.ext (funext fun s ↦ Fin.ext (inventoryOrder_eq_of_le (d.2 s)))

/-- Clamping a policy preserves its induced Markov transition matrix. -/
theorem mdpPolicyTransitionMatrix_inventoryClamp (C : ℕ) (p : unitInterval)
    (d : Fin (C + 1) → Fin (C + 1)) :
    mdpPolicyTransitionMatrix (inventoryKernel C p)
        (deterministicPolicyMatrix (inventoryClamp d).1) =
      mdpPolicyTransitionMatrix (inventoryKernel C p) (deterministicPolicyMatrix d) := by
  ext s s'
  rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, inventoryClamp_apply]
  exact inventoryKernel_clamp C p s (d s) s'

private lemma policyStationary_inventoryClamp {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (d : Fin (C + 1) → Fin (C + 1)) :
    policyStationary ((isUnichainMDP_inventoryKernel hp).isUnichain_deterministic
        (inventoryClamp d).1) =
      policyStationary ((isUnichainMDP_inventoryKernel hp).isUnichain_deterministic d) := by
  let hU := isUnichainMDP_inventoryKernel (C := C) hp
  let hPc := hU.isUnichain_deterministic (inventoryClamp d).1
  let hPd := hU.isUnichain_deterministic d
  symm
  refine eq_policyStationary hPc (isProbDist_policyStationary hPd) ?_
  rw [mdpPolicyTransitionMatrix_inventoryClamp]
  exact isStationaryMeasure_policyStationary hPd

/-- Clamping preserves the steady-state average reward `mvMean`. -/
theorem mvMean_inventoryClamp {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ)) (b h l : ℝ)
    (d : Fin (C + 1) → Fin (C + 1)) :
    mvMean (isUnichainMDP_inventoryKernel hp) (inventoryReward C p b h l) (inventoryClamp d).1 =
      mvMean (isUnichainMDP_inventoryKernel hp) (inventoryReward C p b h l) d := by
  rw [mvMean_eq_sum, mvMean_eq_sum, policyStationary_inventoryClamp hp d]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [inventoryClamp_apply, inventoryReward_clamp]

/-- Clamping preserves the steady-state reward variance `mvVar`. -/
theorem mvVar_inventoryClamp {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ)) (b h l : ℝ)
    (d : Fin (C + 1) → Fin (C + 1)) :
    mvVar (isUnichainMDP_inventoryKernel hp) (inventoryReward C p b h l) (inventoryClamp d).1 =
      mvVar (isUnichainMDP_inventoryKernel hp) (inventoryReward C p b h l) d := by
  rw [mvVar_eq_sum, mvVar_eq_sum, policyStationary_inventoryClamp hp d,
    mvMean_inventoryClamp hp b h l d]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [inventoryClamp_apply, inventoryReward_clamp]

/-- Clamping preserves the generalized `(β, w)`-weighted mean-variance objective `mvGenObj`. -/
theorem mvGenObj_inventoryClamp {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ)) (β w b h l : ℝ)
    (d : Fin (C + 1) → Fin (C + 1)) :
    mvGenObj (isUnichainMDP_inventoryKernel hp) β w (inventoryReward C p b h l)
        (inventoryClamp d).1 =
      mvGenObj (isUnichainMDP_inventoryKernel hp) β w (inventoryReward C p b h l) d := by
  rw [mvGenObj_def, mvGenObj_def, mvVar_inventoryClamp hp, mvMean_inventoryClamp hp]

/-- Clamping preserves the combined mean-variance objective `mvObj`. -/
theorem mvObj_inventoryClamp {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ)) (β b h l : ℝ)
    (d : Fin (C + 1) → Fin (C + 1)) :
    mvObj (isUnichainMDP_inventoryKernel hp) β (inventoryReward C p b h l) (inventoryClamp d).1 =
      mvObj (isUnichainMDP_inventoryKernel hp) β (inventoryReward C p b h l) d := by
  rw [mvObj_def, mvObj_def]
  exact mvGenObj_inventoryClamp hp β 1 b h l d

/-- Global optimization of `mvObj` over unconstrained policies `Fin (C + 1) → Fin (C + 1)`
coincides with minimization over the `(C + 1)!` admissible policies. -/
theorem mvOptVal_inventory_eq_min_admissible {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (β b h l : ℝ) :
    let hU := isUnichainMDP_inventoryKernel hp
    let r := inventoryReward C p b h l
    mvOptVal hU β r =
      Finset.univ.inf' Finset.univ_nonempty (fun d : InventoryAdmissiblePolicy C ↦
        mvObj hU β r d.1) := by
  dsimp only
  let hU := isUnichainMDP_inventoryKernel (C := C) hp
  let r := inventoryReward C p b h l
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun d _ ↦ ?_
    exact mvOptVal_le hU β r d.1
  · obtain ⟨dstar, hdstar⟩ := exists_mvObj_eq_mvOptVal hU β r
    calc Finset.univ.inf' Finset.univ_nonempty
          (fun d : InventoryAdmissiblePolicy C ↦ mvObj hU β r d.1)
        ≤ mvObj hU β r (inventoryClamp dstar).1 :=
          Finset.inf'_le (fun d : InventoryAdmissiblePolicy C ↦ mvObj hU β r d.1)
            (Finset.mem_univ (inventoryClamp dstar))
      _ = mvObj hU β r dstar := mvObj_inventoryClamp hp β b h l dstar
      _ = mvOptVal hU β r := hdstar

/-- `mvOptVal` attains the minimum of `mvObj` on the set of admissible policies. -/
theorem isLeast_mvObj_inventoryAdmissible {C : ℕ} {p : unitInterval} (hp : 0 < (p : ℝ))
    (β b h l : ℝ) :
    let hU := isUnichainMDP_inventoryKernel hp
    let r := inventoryReward C p b h l
    IsLeast (Set.range fun d : InventoryAdmissiblePolicy C ↦ mvObj hU β r d.1)
      (mvOptVal hU β r) := by
  dsimp only
  let hU := isUnichainMDP_inventoryKernel (C := C) hp
  let r := inventoryReward C p b h l
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun d : InventoryAdmissiblePolicy C ↦ mvObj hU β r d.1)
  refine ⟨⟨d, ?_⟩, ?_⟩
  · rw [mvOptVal_inventory_eq_min_admissible hp β b h l, hd]
  · rintro _ ⟨d', rfl⟩
    exact mvOptVal_le hU β r d'.1

end AdmissiblePolicies

/-! ### 3. Default Numerical Instance and Reward Scaling Invariance -/

section DefaultInstance

/-- Default demand probability `p = 0.6 = 3 / 5` for the inventory experiment. -/
noncomputable def inventoryDefaultP : unitInterval :=
  ⟨3 / 5, by norm_num, by norm_num⟩

lemma inventoryDefaultP_def :
    inventoryDefaultP = ⟨3 / 5, by norm_num, by norm_num⟩ := rfl

@[simp, grind =]
lemma coe_inventoryDefaultP : (inventoryDefaultP : ℝ) = 3 / 5 := rfl

/-- Default inventory transition kernel with capacity `C = 4` and `p = 3 / 5`. -/
noncomputable def inventoryDefaultKernel : Fin 5 → Fin 5 → Fin 5 → ℝ :=
  inventoryKernel 4 inventoryDefaultP

lemma inventoryDefaultKernel_def :
    inventoryDefaultKernel = inventoryKernel 4 inventoryDefaultP := rfl

/-- Default expected one-step reward with `C = 4`, `p = 3 / 5`, `b = 1`, `h = 0.7`, `l = 2.9`. -/
noncomputable def inventoryDefaultReward : Fin 5 → Fin 5 → ℝ :=
  inventoryReward 4 inventoryDefaultP 1 (7 / 10) (29 / 10)

lemma inventoryDefaultReward_def :
    inventoryDefaultReward = inventoryReward 4 inventoryDefaultP 1 (7 / 10) (29 / 10) := rfl

/-- The default numerical instance (`C = 4`, `p = 3 / 5`) is a nontrivial unichain MDP on
`Fin 5`. -/
theorem isUnichainMDP_inventoryDefaultKernel :
    Nontrivial (Fin 5) ∧ IsUnichainMDP inventoryDefaultKernel :=
  ⟨inferInstance, by
    rw [inventoryDefaultKernel_def]
    exact isUnichainMDP_inventoryKernel (by norm_num)⟩

/-- Exact cardinality `(4 + 1)! = 120` of the admissible policy space in the default numerical
instance. -/
theorem card_inventoryDefaultAdmissiblePolicies :
    Fintype.card {d : Fin 5 → Fin 5 // ∀ s, (d s).1 ≤ 4 - s.1} = 120 := by
  rw [fintype_card_inventoryAdmissiblePolicy 4]
  norm_num [Nat.factorial]

/-- Active witness for the default numerical experiment (`C = 4`, `p = 3/5`, `b = 1`, `h = 0.7`,
`l = 2.9`, `β = 10`): certifies `Nontrivial (Fin 5)`, `(3/5)^4` Doeblin minorization at state `0`,
nonpositivity of rewards and steady-state means, `(4 + 1)! = 120` admissible policies, reduction of
unconstrained `mvOptVal` to admissible policies, and bilevel attainment on
`[mvMinReward, mvMaxReward]`. -/
theorem inventoryDefault_witness :
    let hU := isUnichainMDP_inventoryDefaultKernel.2
    Nontrivial (Fin 5) ∧
      (∀ s a : Fin 5, (3 / 5 : ℝ) ^ 4 ≤ inventoryDefaultKernel s a 0 ∧
        0 < inventoryDefaultKernel s a 0) ∧
      (∀ s a : Fin 5, inventoryDefaultReward s a ≤ 0) ∧
      Fintype.card (InventoryAdmissiblePolicy 4) = 120 ∧
      mvOptVal hU 10 inventoryDefaultReward =
        Finset.univ.inf' Finset.univ_nonempty
          (fun d : InventoryAdmissiblePolicy 4 ↦ mvObj hU 10 inventoryDefaultReward d.1) ∧
      IsLeast
        (mvPseudoOptVal hU 10 inventoryDefaultReward ''
          Set.Icc (mvMinReward inventoryDefaultReward) (mvMaxReward inventoryDefaultReward))
        (mvOptVal hU 10 inventoryDefaultReward) := by
  dsimp only
  have hp : 0 < (inventoryDefaultP : ℝ) := by norm_num
  refine ⟨inferInstance, fun s a ↦ ?_, fun s a ↦ ?_, card_inventoryDefaultAdmissiblePolicies,
    ?_, ?_⟩
  · rw [inventoryDefaultKernel_def]
    refine ⟨?_, inventoryKernel_pos_zero hp s a⟩
    simpa only [coe_inventoryDefaultP] using pow_le_inventoryKernel_zero 4 inventoryDefaultP s a
  · rw [inventoryDefaultReward_def]
    exact inventoryReward_nonpos inventoryDefaultP (by norm_num) (by norm_num) (by norm_num) s a
  · simp only [inventoryDefaultKernel_def, inventoryDefaultReward_def]
    exact mvOptVal_inventory_eq_min_admissible hp 10 1 (7 / 10) (29 / 10)
  · exact isLeast_image_mvPseudoOptVal_Icc isUnichainMDP_inventoryDefaultKernel.2
      (by norm_num) inventoryDefaultReward

/-- Optimal admissible policy `d* = (2, 0, 2, 1, 0)` for the default capacity-`4` inventory
control instance (`C = 4`, `p = 3/5`, `b = 1`, `h = 0.7`, `l = 2.9`, `β = 10`). -/
def inventoryDefaultOptPolicy : InventoryAdmissiblePolicy 4 :=
  ⟨![2, 0, 2, 1, 0], by decide⟩

lemma inventoryDefaultOptPolicy_def :
    inventoryDefaultOptPolicy = ⟨![2, 0, 2, 1, 0], by decide⟩ := rfl

@[simp, grind =]
lemma inventoryDefaultOptPolicy_apply (s : Fin 5) :
    inventoryDefaultOptPolicy.1 s = ![2, 0, 2, 1, 0] s := rfl

private lemma inventoryDefaultKernel_apply_sum (s a s' : Fin 5) :
    inventoryDefaultKernel s a s' =
      ∑ ξ ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
        if (s.1 + min a.1 (4 - s.1) - ξ : ℕ) = s'.1 then
          ((4 : ℕ).choose ξ : ℝ) * (3 / 5 : ℝ) ^ ξ * (1 - 3 / 5 : ℝ) ^ (4 - ξ)
        else 0 := by
  rw [inventoryDefaultKernel_def, inventoryKernel_apply]
  have hIic : (Finset.Iic 4 : Finset ℕ) = {0, 1, 2, 3, 4} := by decide
  rw [hIic]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [Fin.ext_iff, inventoryNextState_val, inventoryOrder_def, binomial_real_singleton,
    coe_inventoryDefaultP]

private lemma inventoryDefaultReward_apply_sum (s a : Fin 5) :
    inventoryDefaultReward s a =
      -∑ ξ ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
        ((Nat.choose 4 ξ : ℝ) * (3 / 5 : ℝ) ^ ξ * (1 - 3 / 5 : ℝ) ^ (4 - ξ)) *
          (1 * ((min a.1 (4 - s.1) : ℕ) : ℝ) +
            (7 / 10 : ℝ) * ((s.1 + min a.1 (4 - s.1) - ξ : ℕ) : ℝ) +
            (29 / 10 : ℝ) * max ((ξ : ℝ) - ((s.1 + min a.1 (4 - s.1) : ℕ) : ℝ)) 0) := by
  rw [inventoryDefaultReward_def, inventoryReward_eq_sum]
  have hIic : (Finset.Iic 4 : Finset ℕ) = {0, 1, 2, 3, 4} := by decide
  rw [hIic, coe_inventoryDefaultP]
  simp only [inventoryNextState_val, inventoryOrder_def]

private def invDefKernelNum (s a s' : Fin 5) : ℤ :=
  (if s.1 + min a.1 (4 - s.1) = s'.1 then 16 else 0) +
  (if s.1 + min a.1 (4 - s.1) - 1 = s'.1 then 96 else 0) +
  (if s.1 + min a.1 (4 - s.1) - 2 = s'.1 then 216 else 0) +
  (if s.1 + min a.1 (4 - s.1) - 3 = s'.1 then 216 else 0) +
  (if s.1 + min a.1 (4 - s.1) - 4 = s'.1 then 81 else 0)

private lemma inventoryDefaultKernel_eq_div (s a s' : Fin 5) :
    inventoryDefaultKernel s a s' = (invDefKernelNum s a s' : ℝ) / 625 := by
  rw [inventoryDefaultKernel_apply_sum, invDefKernelNum]
  have hc2 : Nat.choose 4 2 = 6 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  simp only [add_div]
  have h0 : (if s.1 + min a.1 (4 - s.1) - 0 = s'.1 then
        ((Nat.choose 4 0 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 0 * (1 - 3 / 5 : ℝ) ^ (4 - 0) else 0) =
      (if s.1 + min a.1 (4 - s.1) = s'.1 then (16 : ℝ) else 0) / 625 := by
    simp only [Nat.sub_zero]
    split_ifs <;> norm_num
  have h1 : (if s.1 + min a.1 (4 - s.1) - 1 = s'.1 then
        ((Nat.choose 4 1 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 1 * (1 - 3 / 5 : ℝ) ^ (4 - 1) else 0) =
      (if s.1 + min a.1 (4 - s.1) - 1 = s'.1 then (96 : ℝ) else 0) / 625 := by
    split_ifs <;> norm_num
  have h2 : (if s.1 + min a.1 (4 - s.1) - 2 = s'.1 then
        ((Nat.choose 4 2 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2 * (1 - 3 / 5 : ℝ) ^ (4 - 2) else 0) =
      (if s.1 + min a.1 (4 - s.1) - 2 = s'.1 then (216 : ℝ) else 0) / 625 := by
    split_ifs <;> norm_num [hc2]
  have h3 : (if s.1 + min a.1 (4 - s.1) - 3 = s'.1 then
        ((Nat.choose 4 3 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 3 * (1 - 3 / 5 : ℝ) ^ (4 - 3) else 0) =
      (if s.1 + min a.1 (4 - s.1) - 3 = s'.1 then (216 : ℝ) else 0) / 625 := by
    split_ifs <;> norm_num
  have h4 : (if s.1 + min a.1 (4 - s.1) - 4 = s'.1 then
        ((Nat.choose 4 4 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 4 * (1 - 3 / 5 : ℝ) ^ (4 - 4) else 0) =
      (if s.1 + min a.1 (4 - s.1) - 4 = s'.1 then (81 : ℝ) else 0) / 625 := by
    split_ifs <;> norm_num
  rw [h0, h1, h2, h3, h4]
  ring

private def invDefRewardNum (s a : Fin 5) : ℤ :=
  -((16 * (10 * min a.1 (4 - s.1) + 7 * (s.1 + min a.1 (4 - s.1))) +
     96 * (10 * min a.1 (4 - s.1) + 7 * (s.1 + min a.1 (4 - s.1) - 1) +
       29 * (1 - (s.1 + min a.1 (4 - s.1)))) +
     216 * (10 * min a.1 (4 - s.1) + 7 * (s.1 + min a.1 (4 - s.1) - 2) +
       29 * (2 - (s.1 + min a.1 (4 - s.1)))) +
     216 * (10 * min a.1 (4 - s.1) + 7 * (s.1 + min a.1 (4 - s.1) - 3) +
       29 * (3 - (s.1 + min a.1 (4 - s.1)))) +
     81 * (10 * min a.1 (4 - s.1) + 7 * (s.1 + min a.1 (4 - s.1) - 4) +
       29 * (4 - (s.1 + min a.1 (4 - s.1)))) : ℕ) : ℤ)

private lemma nat_cast_sub_eq_max (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max ((a : ℝ) - (b : ℝ)) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

private lemma inventoryDefaultReward_eq_div (s a : Fin 5) :
    inventoryDefaultReward s a = (invDefRewardNum s a : ℝ) / 6250 := by
  rw [inventoryDefaultReward_apply_sum, invDefRewardNum]
  simp_rw [← nat_cast_sub_eq_max]
  have hc2 : Nat.choose 4 2 = 6 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  norm_num [hc2]
  ring

private def sum5 (f : Fin 5 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4

private lemma sum_fin5_eq (f : Fin 5 → ℤ) :
    ∑ s : Fin 5, f s = sum5 f :=
  Fin.sum_univ_five f

private def invDefZeta0Num (v0 : Fin 5 → ℤ) (Dv0 : ℤ) (s a : Fin 5) : ℤ :=
  39062500 *
      (625 * v0 s + 625 * sum5 v0 - sum5 fun s' ↦ invDefKernelNum s a s' * v0 s') -
    625 * Dv0 * (10 * invDefRewardNum s a ^ 2 - 6250 * invDefRewardNum s a)

private def invDefZeta1Num (v1 : Fin 5 → ℤ) (Dv1 : ℤ) (s a : Fin 5) : ℤ :=
  6250 *
      (625 * v1 s + 625 * sum5 v1 - sum5 fun s' ↦ invDefKernelNum s a s' * v1 s') -
    625 * Dv1 * (-20 * invDefRewardNum s a)

private lemma invDef_eval_of_rat (d : Fin 5 → Fin 5)
    (pi_num : Fin 5 → ℤ) (pi_den : ℤ) (hpi_nonneg : ∀ s, 0 ≤ pi_num s)
    (hpi_sum : sum5 pi_num = pi_den) (hpi_pos : 0 < pi_den)
    (hstat : ∀ j : Fin 5,
      (sum5 fun s ↦ pi_num s * invDefKernelNum s (d s) j) = 625 * pi_num j)
    (mu_num mu_den : ℤ) (hmu_pos : 0 < mu_den)
    (hmu : mu_den * (sum5 fun s ↦ pi_num s * invDefRewardNum s (d s)) =
      6250 * pi_den * mu_num)
    (var_num var_den : ℤ) (hvar_pos : 0 < var_den)
    (hvar : var_den *
        (sum5 fun s ↦ pi_num s * (mu_den * invDefRewardNum s (d s) - 6250 * mu_num) ^ 2) =
      pi_den * (6250 * mu_den) ^ 2 * var_num) :
    let hU := isUnichainMDP_inventoryDefaultKernel.2
    mvMean hU inventoryDefaultReward d = (mu_num : ℝ) / mu_den ∧
      mvVar hU inventoryDefaultReward d = (var_num : ℝ) / var_den ∧
      mvObj hU 10 inventoryDefaultReward d =
        10 * ((var_num : ℝ) / var_den) - (mu_num : ℝ) / mu_den := by
  dsimp only
  let hU := isUnichainMDP_inventoryDefaultKernel.2
  let hPd := hU.isUnichain_deterministic d
  let ν : Fin 5 → ℝ := fun s ↦ (pi_num s : ℝ) / pi_den
  have hpi_ne : (pi_den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hpi_pos.ne'
  have hmu_ne : (mu_den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hmu_pos.ne'
  have hvar_ne : (var_den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hvar_pos.ne'
  have hprob : IsProbDist ν := by
    rw [isProbDist_iff]
    refine ⟨fun s ↦ div_nonneg (by exact_mod_cast hpi_nonneg s)
      (by exact_mod_cast hpi_pos.le), ?_⟩
    rw [← Finset.sum_div, ← Int.cast_sum, sum_fin5_eq, hpi_sum, div_self hpi_ne]
  have hstat_m : IsStationaryMeasure
      (mdpPolicyTransitionMatrix inventoryDefaultKernel (deterministicPolicyMatrix d)) ν := by
    rw [isStationaryMeasure_iff]
    ext j
    rw [Matrix.vecMul, dotProduct]
    simp_rw [ν, mdpPolicyTransitionMatrix_deterministicPolicyMatrix, inventoryDefaultKernel_eq_div]
    have hcast : ((∑ s : Fin 5, pi_num s * invDefKernelNum s (d s) j : ℤ) : ℝ) =
        (625 * pi_num j : ℤ) := by
      rw [sum_fin5_eq, hstat j]
    push_cast at hcast
    calc ∑ s : Fin 5, ((pi_num s : ℝ) / pi_den) * ((invDefKernelNum s (d s) j : ℝ) / 625)
        = (∑ s : Fin 5, (pi_num s : ℝ) * invDefKernelNum s (d s) j) / ((pi_den : ℝ) * 625) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = (625 * (pi_num j : ℝ)) / ((pi_den : ℝ) * 625) := by rw [hcast]
      _ = (pi_num j : ℝ) / pi_den := by field_simp [hpi_ne]
  have hpi_eq : policyStationary hPd = ν := (eq_policyStationary hPd hprob hstat_m).symm
  have hmean : mvMean hU inventoryDefaultReward d = (mu_num : ℝ) / mu_den := by
    rw [mvMean_eq_sum, hpi_eq]
    simp_rw [ν, inventoryDefaultReward_eq_div]
    have hcast : ((mu_den * ∑ s : Fin 5, pi_num s * invDefRewardNum s (d s) : ℤ) : ℝ) =
        (6250 * pi_den * mu_num : ℤ) := by
      rw [sum_fin5_eq, hmu]
    push_cast at hcast
    calc ∑ s : Fin 5, ((pi_num s : ℝ) / pi_den) * ((invDefRewardNum s (d s) : ℝ) / 6250)
        = ((mu_den : ℝ) * ∑ s : Fin 5, (pi_num s : ℝ) * invDefRewardNum s (d s)) /
            ((pi_den : ℝ) * 6250 * mu_den) := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            field_simp [hpi_ne, hmu_ne]
      _ = (6250 * (pi_den : ℝ) * mu_num) / ((pi_den : ℝ) * 6250 * mu_den) := by rw [hcast]
      _ = (mu_num : ℝ) / mu_den := by field_simp [hpi_ne, hmu_ne]
  have hvar_eq : mvVar hU inventoryDefaultReward d = (var_num : ℝ) / var_den := by
    rw [mvVar_eq_sum, hpi_eq, hmean]
    simp_rw [ν, inventoryDefaultReward_eq_div]
    have hcast : ((var_den *
          ∑ s : Fin 5, pi_num s * (mu_den * invDefRewardNum s (d s) - 6250 * mu_num) ^ 2 : ℤ) : ℝ) =
        (pi_den * (6250 * mu_den) ^ 2 * var_num : ℤ) := by
      rw [sum_fin5_eq, hvar]
    push_cast at hcast
    calc ∑ s : Fin 5, ((pi_num s : ℝ) / pi_den) *
            ((invDefRewardNum s (d s) : ℝ) / 6250 - (mu_num : ℝ) / mu_den) ^ 2
        = ((var_den : ℝ) * ∑ s : Fin 5, (pi_num s : ℝ) *
            ((mu_den : ℝ) * invDefRewardNum s (d s) - 6250 * mu_num) ^ 2) /
            ((pi_den : ℝ) * (6250 * mu_den) ^ 2 * var_den) := by
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            field_simp [hpi_ne, hmu_ne, hvar_ne]
      _ = ((pi_den : ℝ) * (6250 * mu_den) ^ 2 * var_num) /
            ((pi_den : ℝ) * (6250 * mu_den) ^ 2 * var_den) := by rw [hcast]
      _ = (var_num : ℝ) / var_den := by field_simp [hpi_ne, hmu_ne, hvar_ne]
  exact ⟨hmean, hvar_eq, by rw [mvObj_eq_sub, hmean, hvar_eq]⟩

private lemma invDef_unichainPotential_eq (d : Fin 5 → Fin 5) (c : Fin 5 → Fin 5 → ℝ)
    (v : Fin 5 → ℝ)
    (hv : ∀ s : Fin 5,
      v s - ∑ s' : Fin 5, inventoryDefaultKernel s (d s) s' * v s' + ∑ s' : Fin 5, v s' =
        c s (d s)) :
    let hU := isUnichainMDP_inventoryDefaultKernel.2
    unichainPotential c (hU.isUnichain_deterministic d) = v := by
  dsimp only
  let hU := isUnichainMDP_inventoryDefaultKernel.2
  let hPd := hU.isUnichain_deterministic d
  change unichainPotential c hPd = v
  let B := 1 - mdpPolicyTransitionMatrix inventoryDefaultKernel (deterministicPolicyMatrix d) +
    Matrix.of fun _ _ : Fin 5 ↦ (1 : ℝ)
  have hBv : B *ᵥ v = mdpPolicyCost c (deterministicPolicyMatrix d) := by
    ext s
    rw [Matrix.mulVec, dotProduct, mdpPolicyCost_deterministicPolicyMatrix, ← hv s]
    have hterm (s' : Fin 5) : B s s' * v s' =
        (if s = s' then v s' else 0) - inventoryDefaultKernel s (d s) s' * v s' + v s' := by
      simp only [B, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  calc unichainPotential c hPd
      = B⁻¹ *ᵥ (B *ᵥ v) := by rw [unichainPotential_def, hBv]
    _ = (B⁻¹ * B) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = v := by rw [hPd.inv_mul_one_sub_add_ones, Matrix.one_mulVec]

private lemma invDef_optimal_at_rat (d : Fin 5 → Fin 5)
    (v0_num : Fin 5 → ℤ) (Dv0 : ℤ) (hDv0 : 0 < Dv0)
    (v1_num : Fin 5 → ℤ) (Dv1 : ℤ) (hDv1 : 0 < Dv1)
    (hpoiss0 : ∀ s : Fin 5,
      39062500 * (625 * v0_num s - (sum5 fun s' ↦ invDefKernelNum s (d s) s' * v0_num s') +
        625 * sum5 v0_num) =
      625 * Dv0 * (10 * invDefRewardNum s (d s) ^ 2 - 6250 * invDefRewardNum s (d s)))
    (hpoiss1 : ∀ s : Fin 5,
      6250 * (625 * v1_num s - (sum5 fun s' ↦ invDefKernelNum s (d s) s' * v1_num s') +
        625 * sum5 v1_num) =
      625 * Dv1 * (-20 * invDefRewardNum s (d s)))
    (y_num y_den : ℤ) (hy : 0 < y_den)
    (hdual : ∀ s a : Fin 5,
      y_den * Dv1 * invDefZeta0Num v0_num Dv0 s a +
        y_num * 6250 * Dv0 * invDefZeta1Num v1_num Dv1 s a ≤ 0) :
    let hU := isUnichainMDP_inventoryDefaultKernel.2
    mvPseudoObj hU 10 inventoryDefaultReward d ((y_num : ℝ) / y_den) =
      mvPseudoOptVal hU 10 inventoryDefaultReward ((y_num : ℝ) / y_den) := by
  dsimp only
  let hU := isUnichainMDP_inventoryDefaultKernel.2
  let hPd := hU.isUnichain_deterministic d
  let c₀ := mvBaseCost 10 1 inventoryDefaultReward
  let c₁ := mvSlopeCost 10 inventoryDefaultReward
  let v₀ : Fin 5 → ℝ := fun s ↦ (v0_num s : ℝ) / Dv0
  let v₁ : Fin 5 → ℝ := fun s ↦ (v1_num s : ℝ) / Dv1
  have hDv0_ne : (Dv0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDv0.ne'
  have hDv1_ne : (Dv1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hDv1.ne'
  have hy_ne : (y_den : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  have hv0 : unichainPotential c₀ hPd = v₀ := by
    refine invDef_unichainPotential_eq d c₀ v₀ fun s ↦ ?_
    simp only [c₀, mvBaseCost_apply, one_mul, v₀]
    simp_rw [inventoryDefaultKernel_eq_div, inventoryDefaultReward_eq_div]
    have hcast : ((39062500 * (625 * v0_num s -
          ∑ s' : Fin 5, invDefKernelNum s (d s) s' * v0_num s' +
          625 * ∑ s' : Fin 5, v0_num s') : ℤ) : ℝ) =
        (625 * Dv0 * (10 * invDefRewardNum s (d s) ^ 2 - 6250 * invDefRewardNum s (d s)) : ℤ) := by
      rw [sum_fin5_eq, sum_fin5_eq, hpoiss0 s]
    push_cast at hcast
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    field_simp [hDv0_ne]
    linear_combination hcast
  have hv1 : unichainPotential c₁ hPd = v₁ := by
    refine invDef_unichainPotential_eq d c₁ v₁ fun s ↦ ?_
    simp only [c₁, mvSlopeCost_apply, v₁]
    simp_rw [inventoryDefaultKernel_eq_div, inventoryDefaultReward_eq_div]
    have hcast : ((6250 * (625 * v1_num s -
          ∑ s' : Fin 5, invDefKernelNum s (d s) s' * v1_num s' +
          625 * ∑ s' : Fin 5, v1_num s') : ℤ) : ℝ) =
        (625 * Dv1 * (-20 * invDefRewardNum s (d s)) : ℤ) := by
      rw [sum_fin5_eq, sum_fin5_eq, hpoiss1 s]
    push_cast at hcast
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    field_simp [hDv1_ne]
    linear_combination hcast
  have hrc0 (s a : Fin 5) :
      unichainReducedCost inventoryDefaultKernel c₀ (unichainPotential c₀ hPd) (s, a) =
        (invDefZeta0Num v0_num Dv0 s a : ℝ) / (625 * Dv0 * 39062500) := by
    rw [unichainReducedCost_mvBaseCost_eq, hv0]
    simp only [one_mul, v₀, invDefZeta0Num, ← sum_fin5_eq]
    simp_rw [inventoryDefaultKernel_eq_div, inventoryDefaultReward_eq_div]
    push_cast
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    field_simp [hDv0_ne]
    ring
  have hrc1 (s a : Fin 5) :
      unichainReducedCost inventoryDefaultKernel c₁ (unichainPotential c₁ hPd) (s, a) =
        (invDefZeta1Num v1_num Dv1 s a : ℝ) / (625 * Dv1 * 6250) := by
    rw [unichainReducedCost_mvSlopeCost_eq, hv1]
    simp only [v₁, invDefZeta1Num, ← sum_fin5_eq]
    simp_rw [inventoryDefaultKernel_eq_div, inventoryDefaultReward_eq_div]
    push_cast
    simp_rw [div_mul_div_comm, ← Finset.sum_div]
    field_simp [hDv1_ne]
    ring
  let y : ℝ := (y_num : ℝ) / y_den
  have hlin (sa : Fin 5 × Fin 5) :
      unichainReducedCost inventoryDefaultKernel c₀ (unichainPotential c₀ hPd) sa +
        y * unichainReducedCost inventoryDefaultKernel c₁ (unichainPotential c₁ hPd) sa ≤ 0 := by
    rcases sa with ⟨s, a⟩
    rw [hrc0 s a, hrc1 s a]
    have hnum_le : ((y_den * Dv1 * invDefZeta0Num v0_num Dv0 s a +
        y_num * 6250 * Dv0 * invDefZeta1Num v1_num Dv1 s a : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast hdual s a
    have hden_pos : (0 : ℝ) < 625 * 39062500 * Dv0 * Dv1 * y_den := by positivity
    have heq : (invDefZeta0Num v0_num Dv0 s a : ℝ) / (625 * Dv0 * 39062500) +
          y * ((invDefZeta1Num v1_num Dv1 s a : ℝ) / (625 * Dv1 * 6250)) =
        ((y_den * Dv1 * invDefZeta0Num v0_num Dv0 s a +
            y_num * 6250 * Dv0 * invDefZeta1Num v1_num Dv1 s a : ℤ) : ℝ) /
          (625 * 39062500 * Dv0 * Dv1 * y_den) := by
      dsimp only [y]
      push_cast
      field_simp [hDv0_ne, hDv1_ne, hy_ne]
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le
  have hdualFeas :
      LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix inventoryDefaultKernel)
        (Function.uncurry (mvAuxCost 10 1 inventoryDefaultReward y))
        (unichainPotential (mvAuxCost 10 1 inventoryDefaultReward y) hPd) := by
    rw [isDualFeasible_mvAuxCost_deterministic_iff hU.isMDPTransitionKernel 10 1
      inventoryDefaultReward y hPd]
    refine ⟨fun sa h0 ↦ ?_, ?_, ?_⟩
    · have hsa := hlin sa
      rw [h0, mul_zero, add_zero] at hsa
      exact hsa
    · rw [unichainParamLower_mvCost_le_iff]
      intro sa hsa
      rw [EReal.coe_le_coe_iff, div_le_iff_of_neg hsa]
      linarith [hlin sa]
    · rw [le_unichainParamUpper_mvCost_iff]
      intro sa hsa
      rw [EReal.coe_le_coe_iff, le_div_iff₀ hsa]
      linarith [hlin sa]
  rw [mvPseudoObj_def, mvPseudoGenObj_def, mvPseudoOptVal_def, mvPseudoGenOptVal_def]
  exact policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential hU _ hdualFeas

/-- Exact global mean-variance optimal value `mvOptVal = 48379791760946507 / 10751753955078125`
for the default capacity-`4` inventory control MDP (`C = 4`, `p = 3/5`, `b = 1`, `h = 0.7`,
`l = 2.9`, `β = 10`), certified by a 4-point Algorithm 1-Plus cover of
`[mvMinReward inventoryDefaultReward, 0]`:
- Half-plane of `d* = (2, 0, 2, 1, 0)`: `(-∞, -48379791760946507 / 10751753955078125]`;
- `y₁ = -9 / 2` with `d* = (2, 0, 2, 1, 0)`:
  `[-1184594078 / 231859375, -902140297 / 231859375]`;
- `y₂ = -89 / 25` with `d* = (2, 0, 2, 1, 0)`:
  `[-902140297 / 231859375, -748698453 / 231859375]`;
- `y₃ = -2` with `d₂ = (3, 2, 2, 1, 0)`:
  `[-8324107 / 2556250, -1900893 / 2556250]`;
- `y₄ = 0` with `d₃ = (3, 2, 1, 1, 0)`:
  `[-10474003 / 3306250, 10474003 / 3306250]`. -/
theorem mvOptVal_inventoryDefault_eq :
    mvOptVal isUnichainMDP_inventoryDefaultKernel.2 10 inventoryDefaultReward =
      48379791760946507 / 10751753955078125 := by
  let hU := isUnichainMDP_inventoryDefaultKernel.2
  let r := inventoryDefaultReward
  let dStar : Fin 5 → Fin 5 := inventoryDefaultOptPolicy.1
  let d2 : Fin 5 → Fin 5 := ![3, 2, 2, 1, 0]
  let d3 : Fin 5 → Fin 5 := ![3, 2, 1, 1, 0]
  have hevalStar :
      mvMean hU r dStar = ((-902140297 : ℤ) : ℝ) / (231859375 : ℤ) ∧
        mvVar hU r dStar = ((3272927337999816 : ℤ) : ℝ) / (53758769775390625 : ℤ) ∧
        mvObj hU 10 r dStar =
          10 * (((3272927337999816 : ℤ) : ℝ) / (53758769775390625 : ℤ)) -
            ((-902140297 : ℤ) : ℝ) / (231859375 : ℤ) :=
    invDef_eval_of_rat dStar
      ![37681875, 6660000, 1666224, 311808, 51968] 46371875
      (by decide) (by decide) (by decide) (by decide)
      (-902140297) 231859375 (by decide) (by decide)
      3272927337999816 53758769775390625 (by decide) (by decide)
  have heval2 :
      mvMean hU r d2 = ((-8324107 : ℤ) : ℝ) / (2556250 : ℤ) ∧
        mvVar hU r d2 = ((510584305236 : ℤ) : ℝ) / (1633603515625 : ℤ) ∧
        mvObj hU 10 r d2 =
          10 * (((510584305236 : ℤ) : ℝ) / (1633603515625 : ℤ)) -
            ((-8324107 : ℤ) : ℝ) / (2556250 : ℤ) :=
    invDef_eval_of_rat d2
      ![97281, 88344, 52704, 15504, 1792] 255625
      (by decide) (by decide) (by decide) (by decide)
      (-8324107) 2556250 (by decide) (by decide)
      510584305236 1633603515625 (by decide) (by decide)
  have heval3 :
      mvMean hU r d3 = ((-10474003 : ℤ) : ℝ) / (3306250 : ℤ) ∧
        mvVar hU r d3 = ((1543261676892 : ℤ) : ℝ) / (2732822265625 : ℤ) ∧
        mvObj hU 10 r d3 =
          10 * (((1543261676892 : ℤ) : ℝ) / (2732822265625 : ℤ)) -
            ((-10474003 : ℤ) : ℝ) / (3306250 : ℤ) :=
    invDef_eval_of_rat d3
      ![153657, 114264, 52704, 9744, 256] 330625
      (by decide) (by decide) (by decide) (by decide)
      (-10474003) 3306250 (by decide) (by decide)
      1543261676892 2732822265625 (by decide) (by decide)
  have hmeanStar : mvMean hU r dStar = -(902140297 / 231859375) := by
    rw [hevalStar.1]
    norm_num
  have hvarStar : mvVar hU r dStar = 3272927337999816 / 53758769775390625 := by
    rw [hevalStar.2.1]
    norm_num
  have hobjStar : mvObj hU 10 r dStar = 48379791760946507 / 10751753955078125 := by
    rw [hevalStar.2.2]
    norm_num
  have hmean2 : mvMean hU r d2 = -(8324107 / 2556250) := by
    rw [heval2.1]
    norm_num
  have hobjStar_le_2 : mvObj hU 10 r dStar ≤ mvObj hU 10 r d2 := by
    rw [hobjStar, heval2.2.2]
    norm_num
  have hmean3 : mvMean hU r d3 = -(10474003 / 3306250) := by
    rw [heval3.1]
    norm_num
  have hobjStar_le_3 : mvObj hU 10 r dStar ≤ mvObj hU 10 r d3 := by
    rw [hobjStar, heval3.2.2]
    norm_num
  let v0Star : Fin 5 → ℤ :=
    ![18674248434428, 21747711500053, 828369431303, -(6909937209322), -(11750001662447)]
  let v1Star : Fin 5 → ℤ :=
    ![11312362438, 12555731188, 2695424938, -(1941762562), -(6578950062)]
  have hopt1 : mvPseudoObj hU 10 r dStar (-(9 / 2)) = mvPseudoOptVal hU 10 r (-(9 / 2)) := by
    have h := invDef_optimal_at_rat dStar v0Star 144912109375 (by decide)
      v1Star 231859375 (by decide) (by decide) (by decide) (-9) 2 (by decide) (by decide)
    norm_num at h
    exact h
  have hopt2 : mvPseudoObj hU 10 r dStar (-(89 / 25)) = mvPseudoOptVal hU 10 r (-(89 / 25)) := by
    have h := invDef_optimal_at_rat dStar v0Star 144912109375 (by decide)
      v1Star 231859375 (by decide) (by decide) (by decide) (-89) 25 (by decide) (by decide)
    norm_num at h
    exact h
  have hopt3 : mvPseudoObj hU 10 r d2 (-2) = mvPseudoOptVal hU 10 r (-2) := by
    have h := invDef_optimal_at_rat d2
      ![489371664276, 214849586151, 101595014276, -(111692095099), -(245096391974)]
      3994140625 (by decide)
      ![59264464, 33701964, 22320714, -(3241786), -(28804286)]
      1278125 (by decide) (by decide) (by decide) (-2) 1 (by decide) (by decide)
    norm_num at h
    exact h
  have hopt4 : mvPseudoObj hU 10 r d3 0 = mvPseudoOptVal hU 10 r 0 := by
    have h := invDef_optimal_at_rat d3
      ![660200490594, 305134037469, 53387896844, -(141092643781), -(313637565656)]
      5166015625 (by decide)
      ![81400506, 48338006, 15275506, -(3605744), -(36668244)]
      1653125 (by decide) (by decide) (by decide) 0 1 (by decide) (by decide)
    norm_num at h
    exact h
  have hle_all : ∀ d : Fin 5 → Fin 5, mvObj hU 10 r dStar ≤ mvObj hU 10 r d := by
    intro d
    have hnonpos : mvMean hU r d ≤ 0 := by
      simpa only [hU, inventoryDefaultKernel_def, r, inventoryDefaultReward_def] using
        mvMean_inventoryReward_nonpos (C := 4) (p := inventoryDefaultP) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) d
    by_cases hhp : mvMean hU r d ≤ mvMean hU r dStar - 10 * mvVar hU r dStar
    · exact mvObj_le_of_mvMean_mem_Iic hU (by norm_num) r dStar d hhp
    · push Not at hhp
      have hhp_num : -(48379791760946507 / 10751753955078125 : ℝ) < mvMean hU r d := by
        rw [hmeanStar, hvarStar] at hhp
        linarith
      by_cases hc1 : mvMean hU r d ≤ -(902140297 / 231859375)
      · refine mvObj_le_of_optimal_mvPseudoObj hU (by norm_num) r (-(9 / 2)) hopt1 d ?_
        rw [hmeanStar]
        have habs : |-(9 / 2 : ℝ) - -(902140297 / 231859375)| = 141226890.5 / 231859375 := by
          norm_num
        rw [habs]
        exact ⟨by linarith, by linarith⟩
      · push Not at hc1
        by_cases hc2 : mvMean hU r d ≤ -(748698453 / 231859375)
        · refine mvObj_le_of_optimal_mvPseudoObj hU (by norm_num) r (-(89 / 25)) hopt2 d ?_
          rw [hmeanStar]
          have habs : |-(89 / 25 : ℝ) - -(902140297 / 231859375)| = 76720922 / 231859375 := by
            norm_num
          rw [habs]
          exact ⟨by linarith, by linarith⟩
        · push Not at hc2
          by_cases hc3 : mvMean hU r d ≤ -(1900893 / 2556250)
          · refine hobjStar_le_2.trans
              (mvObj_le_of_optimal_mvPseudoObj hU (by norm_num) r (-2) hopt3 d ?_)
            rw [hmean2]
            have habs : |(-2 : ℝ) - -(8324107 / 2556250)| = 3211607 / 2556250 := by norm_num
            rw [habs]
            exact ⟨by linarith, by linarith⟩
          · push Not at hc3
            refine hobjStar_le_3.trans
              (mvObj_le_of_optimal_mvPseudoObj hU (by norm_num) r 0 hopt4 d ?_)
            rw [hmean3]
            have habs : |(0 : ℝ) - -(10474003 / 3306250)| = 10474003 / 3306250 := by norm_num
            rw [habs]
            exact ⟨by linarith, by linarith⟩
  obtain ⟨dmin, hdmin⟩ := exists_mvObj_eq_mvOptVal hU 10 r
  exact le_antisymm ((mvOptVal_le hU 10 r dStar).trans_eq hobjStar)
    (hobjStar ▸ hdmin ▸ hle_all dmin)

/-- Explicit optimal-policy numerical verification for the default capacity-`4` instance
(`C = 4`, `p = 3/5`, `b = 1`, `h = 0.7`, `l = 2.9`, `β = 10`, matching lines 1048–1052 of
`Global_MV_MDP_v12.tex` where `η* ≈ 4.500` and `y* ≈ -3.891`): the admissible policy
`d* = (2, 0, 2, 1, 0)` achieves exact steady-state mean `-902140297 / 231859375 ∈ (-3.892, -3.890)`,
variance `3272927337999816 / 53758769775390625`, and objective
`48379791760946507 / 10751753955078125 ∈ (4.499, 4.501)`, attaining the exact global minimum
`mvOptVal hU 10 inventoryDefaultReward = 48379791760946507 / 10751753955078125`. -/
theorem inventoryDefault_optPolicy_witness :
    let hU := isUnichainMDP_inventoryDefaultKernel.2
    let d := inventoryDefaultOptPolicy.1
    mvMean hU inventoryDefaultReward d = -(902140297 / 231859375) ∧
      mvMean hU inventoryDefaultReward d ∈ Set.Ioo (-(3892 / 1000)) (-(3890 / 1000)) ∧
      mvVar hU inventoryDefaultReward d = 3272927337999816 / 53758769775390625 ∧
      mvObj hU 10 inventoryDefaultReward d = 48379791760946507 / 10751753955078125 ∧
      mvObj hU 10 inventoryDefaultReward d ∈ Set.Ioo (4499 / 1000) (4501 / 1000) ∧
      mvOptVal hU 10 inventoryDefaultReward = 48379791760946507 / 10751753955078125 := by
  dsimp only
  let hU := isUnichainMDP_inventoryDefaultKernel.2
  let d := inventoryDefaultOptPolicy.1
  have heval :
      mvMean hU inventoryDefaultReward d = ((-902140297 : ℤ) : ℝ) / (231859375 : ℤ) ∧
        mvVar hU inventoryDefaultReward d = ((3272927337999816 : ℤ) : ℝ) / (53758769775390625 : ℤ) ∧
        mvObj hU 10 inventoryDefaultReward d =
          10 * (((3272927337999816 : ℤ) : ℝ) / (53758769775390625 : ℤ)) -
            ((-902140297 : ℤ) : ℝ) / (231859375 : ℤ) :=
    invDef_eval_of_rat d
      ![37681875, 6660000, 1666224, 311808, 51968] 46371875
      (by decide) (by decide) (by decide) (by decide)
      (-902140297) 231859375 (by decide) (by decide)
      3272927337999816 53758769775390625 (by decide) (by decide)
  have hmean : mvMean hU inventoryDefaultReward d = -(902140297 / 231859375) := by
    rw [heval.1]
    norm_num
  have hvar : mvVar hU inventoryDefaultReward d = 3272927337999816 / 53758769775390625 := by
    rw [heval.2.1]
    norm_num
  have hobj : mvObj hU 10 inventoryDefaultReward d = 48379791760946507 / 10751753955078125 := by
    rw [heval.2.2]
    norm_num
  refine ⟨hmean, ?_, hvar, hobj, ?_, mvOptVal_inventoryDefault_eq⟩
  · rw [hmean]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hobj]
    exact ⟨by norm_num, by norm_num⟩

end DefaultInstance

section RewardScaling

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Scaling rewards by `k` scales the steady-state stochastic policy mean by `k`. -/
theorem mvStochMean_const_mul {P : S → A → S → ℝ} (k : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochMean (fun s a ↦ k * r s a) hPπ = k * mvStochMean r hPπ := by
  rw [mvStochMean_eq_sum, mvStochMean_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Scaling rewards by `k` scales the steady-state deterministic policy mean by `k`. -/
theorem mvMean_const_mul {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (k : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvMean hU (fun s a ↦ k * r s a) d = k * mvMean hU r d :=
  mvStochMean_const_mul k r (hU.isUnichain_deterministic d)

/-- Scaling rewards by `k` scales the steady-state stochastic policy variance by `k ^ 2`. -/
theorem mvStochVar_const_mul {P : S → A → S → ℝ} (k : ℝ) (r : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochVar (fun s a ↦ k * r s a) hPπ = k ^ 2 * mvStochVar r hPπ := by
  rw [mvStochVar_eq_sum, mvStochVar_eq_sum, mvStochMean_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Scaling rewards by `k` scales the steady-state deterministic policy variance by `k ^ 2`. -/
theorem mvVar_const_mul {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (k : ℝ) (r : S → A → ℝ)
    (d : S → A) :
    mvVar hU (fun s a ↦ k * r s a) d = k ^ 2 * mvVar hU r d :=
  mvStochVar_const_mul k r (hU.isUnichain_deterministic d)

/-- Scaling rewards by `k ≠ 0` and risk aversion by `1 / k` scales `mvStochObj` by `k`. -/
theorem mvStochObj_div_const_mul {P : S → A → S → ℝ} (β : ℝ) {k : ℝ} (hk : k ≠ 0)
    (r : S → A → ℝ) {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    mvStochObj (β / k) (fun s a ↦ k * r s a) hPπ = k * mvStochObj β r hPπ := by
  rw [mvStochObj_def, mvStochGenObj_def, mvStochObj_def, mvStochGenObj_def,
    mvStochVar_const_mul, mvStochMean_const_mul]
  field_simp [hk]

/-- Scaling rewards by `k ≠ 0` and risk aversion by `1 / k` scales `mvObj` by `k`. -/
theorem mvObj_div_const_mul {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) {k : ℝ}
    (hk : k ≠ 0) (r : S → A → ℝ) (d : S → A) :
    mvObj hU (β / k) (fun s a ↦ k * r s a) d = k * mvObj hU β r d :=
  mvStochObj_div_const_mul β hk r (hU.isUnichain_deterministic d)

/-- **Reward scaling invariance of optimal mean-variance value:** for `0 < k`, scaling rewards by
`k` and setting `β' = β / k` scales `mvOptVal` by `k`. -/
theorem mvOptVal_div_const_mul [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    {k : ℝ} (hk : 0 < k) (r : S → A → ℝ) :
    mvOptVal hU (β / k) (fun s a ↦ k * r s a) = k * mvOptVal hU β r := by
  refine le_antisymm ?_ ?_
  · obtain ⟨d, hd⟩ := exists_mvObj_eq_mvOptVal hU β r
    calc mvOptVal hU (β / k) (fun s a ↦ k * r s a)
        ≤ mvObj hU (β / k) (fun s a ↦ k * r s a) d :=
          mvOptVal_le hU (β / k) (fun s a ↦ k * r s a) d
      _ = k * mvObj hU β r d := mvObj_div_const_mul hU β hk.ne' r d
      _ = k * mvOptVal hU β r := by rw [hd]
  · obtain ⟨d, hd⟩ := exists_mvObj_eq_mvOptVal hU (β / k) (fun s a ↦ k * r s a)
    calc k * mvOptVal hU β r
        ≤ k * mvObj hU β r d := mul_le_mul_of_nonneg_left (mvOptVal_le hU β r d) hk.le
      _ = mvObj hU (β / k) (fun s a ↦ k * r s a) d :=
          (mvObj_div_const_mul hU β hk.ne' r d).symm
      _ = mvOptVal hU (β / k) (fun s a ↦ k * r s a) := hd

/-- **Reward scaling invariance of optimal policies:** for `0 < k`, a deterministic policy `d`
attains `mvOptVal` under `(β / k, k * r)` if and only if it attains `mvOptVal` under `(β, r)`. -/
theorem mvObj_div_const_mul_eq_mvOptVal_iff [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (β : ℝ) {k : ℝ} (hk : 0 < k) (r : S → A → ℝ) (d : S → A) :
    mvObj hU (β / k) (fun s a ↦ k * r s a) d = mvOptVal hU (β / k) (fun s a ↦ k * r s a) ↔
      mvObj hU β r d = mvOptVal hU β r := by
  rw [mvObj_div_const_mul hU β hk.ne' r d, mvOptVal_div_const_mul hU β hk r]
  exact mul_right_inj' hk.ne'

/-- Scaling rewards by `0 < k`, pseudo mean by `k`, and `β` by `1 / k` scales the auxiliary
bilevel MDP value `mvPseudoOptVal` by `k`. -/
theorem mvPseudoOptVal_div_const_mul [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) {k : ℝ} (hk : 0 < k) (r : S → A → ℝ) (y : ℝ) :
    mvPseudoOptVal hU (β / k) (fun s a ↦ k * r s a) (k * y) = k * mvPseudoOptVal hU β r y := by
  have hobj (d : S → A) :
      mvPseudoObj hU (β / k) (fun s a ↦ k * r s a) d (k * y) = k * mvPseudoObj hU β r d y := by
    rw [mvPseudoObj_eq, mvPseudoObj_eq, mvObj_div_const_mul hU β hk.ne' r d, mvMean_const_mul]
    have hdiv : (β / k) * (k * y - k * mvMean hU r d) ^ 2 = k * (β * (y - mvMean hU r d) ^ 2) := by
      field_simp [hk.ne']
    rw [hdiv, ← mul_add]
  refine le_antisymm ?_ ?_
  · calc mvPseudoOptVal hU (β / k) (fun s a ↦ k * r s a) (k * y)
        ≤ mvPseudoObj hU (β / k) (fun s a ↦ k * r s a)
            (optimalAvgGreedyRule hU (mvAuxCost β 1 r y)) (k * y) :=
          mvPseudoOptVal_le hU (β / k) (fun s a ↦ k * r s a) _ (k * y)
      _ = k * mvPseudoObj hU β r (optimalAvgGreedyRule hU (mvAuxCost β 1 r y)) y := hobj _
      _ = k * mvPseudoOptVal hU β r y := by rw [mvPseudoOptVal_optimalAvgGreedyRule]
  · calc k * mvPseudoOptVal hU β r y
        ≤ k * mvPseudoObj hU β r
            (optimalAvgGreedyRule hU (mvAuxCost (β / k) 1 (fun s a ↦ k * r s a) (k * y))) y :=
          mul_le_mul_of_nonneg_left (mvPseudoOptVal_le hU β r _ y) hk.le
      _ = mvPseudoObj hU (β / k) (fun s a ↦ k * r s a)
            (optimalAvgGreedyRule hU (mvAuxCost (β / k) 1 (fun s a ↦ k * r s a) (k * y)))
            (k * y) := (hobj _).symm
      _ = mvPseudoOptVal hU (β / k) (fun s a ↦ k * r s a) (k * y) :=
          mvPseudoOptVal_optimalAvgGreedyRule hU (β / k) (fun s a ↦ k * r s a) (k * y)

end RewardScaling

end Papers.arxiv_2302_13710
