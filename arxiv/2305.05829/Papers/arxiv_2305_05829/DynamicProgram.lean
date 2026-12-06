module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v1), https://arxiv.org/abs/2305.05829v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05829.Model

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal Randomized Online Policies and Dynamic Programming

This module formalizes causal randomized online policies, pathwise capacity feasibility, expected
collected rewards, and the backward-induction dynamic program (Section 2 and Section 3,
`eqn:capacityconstraint`, `eqn:optimal`, `eqn:regret`, and `eqn:backward`) of Jiashuo Jiang's
*"Constant Approximation for Network Revenue Management with Markovian-Correlated Customer
Arrivals"* (`arXiv:2305.05829v1`):

1. **Causal randomized online policies (`RandOnlinePolicy`)**: non-anticipating randomized policies
   satisfying pathwise capacity constraints (`eqn:capacityconstraint`), joint path-decision
   distribution `policyJointPMF` (`policyJointPMF_map_fst`, `policyJointPMF_support_capacity`), and
   expected collected reward `expectedReward`.
2. **Backward-induction dynamic program (`dpVal`)**: the exact Bellman recursion `eqn:backward`,
   conditional expected value-to-go `policyValFrom`, verification `expectedReward_le_dpVal`,
   attainment by an optimal deterministic DP greedy policy `dpGreedyPolicy` (`eqn:optimal`),
   optimal expected reward `optReward`, and approximation ratio `approxRatio` (`eqn:regret`).

## Main declarations

* `Papers.arxiv_2305_05829.boolPMF`, `Papers.arxiv_2305_05829.consumedCap`,
  `Papers.arxiv_2305_05829.remCap`, `Papers.arxiv_2305_05829.RandOnlinePolicy`,
  `Papers.arxiv_2305_05829.policyJointPMF`, `Papers.arxiv_2305_05829.policyJointPMF_map_fst`,
  `Papers.arxiv_2305_05829.policyJointPMF_support_capacity`,
  `Papers.arxiv_2305_05829.pathReward`, `Papers.arxiv_2305_05829.expectedReward`.
* `Papers.arxiv_2305_05829.policyValFrom`,
  `Papers.arxiv_2305_05829.expectedReward_eq_sum_policyValFrom_zero`,
  `Papers.arxiv_2305_05829.dpVal`, `Papers.arxiv_2305_05829.expectedReward_le_dpVal`,
  `Papers.arxiv_2305_05829.dpGreedyPolicy`,
  `Papers.arxiv_2305_05829.dpGreedy_expectedReward_eq_dpVal`,
  `Papers.arxiv_2305_05829.optReward`, `Papers.arxiv_2305_05829.approxRatio`,
  `Papers.arxiv_2305_05829.le_approxRatio`, `Papers.arxiv_2305_05829.approxRatio_le_one`,
  `Papers.arxiv_2305_05829.approxRatio_dpGreedyPolicy_eq_one`.

## Source correspondence

* Section 2 (`sec:problem`), `eqn:capacityconstraint`: `RandOnlinePolicy`,
  `policyJointPMF_support_capacity`, `expectedReward`.
* Equation `eqn:optimal`: `optReward`, `expectedReward_le_dpVal`, `dpGreedyPolicy`,
  `dpGreedy_expectedReward_eq_dpVal`.
* Equation `eqn:regret`: `approxRatio`.
* Section 3 (`sec:UB`), `eqn:backward`: `dpVal`, `dpVal_step`, `dpVal_of_le`.

## Formalization Notes

None for the policy formulation and dynamic program in Section 2 and Section 3 (`eqn:backward`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_05829

section PoliciesAndDP

variable {S : Type*} (inst : NRMInstance S)

/-- Bernoulli distribution on `Bool` returning `true` with probability `q ∈ [0, 1]`. -/
noncomputable def boolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q)) <| by
    rw [Fintype.sum_bool, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (Bool.false_ne_true h).elim),
      ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

@[simp, grind =]
lemma boolPMF_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (boolPMF q hq0 hq1 true).toReal = q := by
  rw [boolPMF, PMF.ofFintype_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ENNReal.toReal_ofReal hq0]

@[simp, grind =]
lemma boolPMF_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (boolPMF q hq0 hq1 false).toReal = 1 - q := by
  rw [boolPMF, PMF.ofFintype_apply,
    ite_eq_right_iff.mpr (fun h ↦ (Bool.false_ne_true h).elim),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

lemma boolPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    boolPMF q hq0 hq1 b = ENNReal.ofReal (if b then q else 1 - q) := by
  rw [boolPMF, PMF.ofFintype_apply]

lemma boolPMF_true_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    boolPMF q hq0 hq1 true ≠ 0 ↔ q ≠ 0 := by
  rw [boolPMF, PMF.ofFintype_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne hq0 h.symm⟩

/-- Cumulative consumption of each resource along prefix states `h : Fin t → S` and decisions
`d : Fin t → Bool`. -/
noncomputable def consumedCap {t : ℕ} (h : Fin t → S) (d : Fin t → Bool) (i : Fin inst.m) : ℝ :=
  ∑ u : Fin t, if d u then reqVal inst (inst.typeOf (h u)) i else 0

lemma consumedCap_def {t : ℕ} (h : Fin t → S) (d : Fin t → Bool) (i : Fin inst.m) :
    consumedCap inst h d i = ∑ u : Fin t, if d u then reqVal inst (inst.typeOf (h u)) i else 0 := by
  rfl

lemma consumedCap_zero (h : Fin 0 → S) (d : Fin 0 → Bool) (i : Fin inst.m) :
    consumedCap inst h d i = 0 := by
  simp [consumedCap_def]

lemma consumedCap_snoc {t : ℕ} (h : Fin t → S) (s' : S) (d : Fin t → Bool) (b : Bool)
    (i : Fin inst.m) :
    consumedCap inst (Fin.snoc h s') (Fin.snoc d b) i =
      consumedCap inst h d i + (if b then reqVal inst (inst.typeOf s') i else 0) := by
  rw [consumedCap_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- Remaining resource capacities `c_t = C - b_t` after prefix states `h` and decisions `d`. -/
noncomputable def remCap {t : ℕ} (h : Fin t → S) (d : Fin t → Bool) (i : Fin inst.m) : ℝ :=
  inst.C i - consumedCap inst h d i

lemma remCap_def {t : ℕ} (h : Fin t → S) (d : Fin t → Bool) (i : Fin inst.m) :
    remCap inst h d i = inst.C i - consumedCap inst h d i := by
  rfl

@[simp, grind =]
lemma remCap_zero (h : Fin 0 → S) (d : Fin 0 → Bool) :
    remCap inst h d = inst.C := by
  ext i
  rw [remCap_def, consumedCap_zero, sub_zero]

lemma remCap_snoc_false {t : ℕ} (h : Fin t → S) (s' : S) (d : Fin t → Bool) :
    remCap inst (Fin.snoc h s') (Fin.snoc d false) = remCap inst h d := by
  ext i
  simp [remCap_def, consumedCap_snoc]

lemma remCap_snoc_true {t : ℕ} (h : Fin t → S) (s' : S) (d : Fin t → Bool) :
    remCap inst (Fin.snoc h s') (Fin.snoc d true) =
      consumeCap inst (remCap inst h d) (inst.typeOf s') := by
  ext i
  simp [remCap_def, consumedCap_snoc, consumeCap_apply]
  ring

/-- Prefix collected reward along states `h : Fin t → S` and decisions `d : Fin t → Bool`. -/
noncomputable def prefixReward {t : ℕ} (h : Fin t → S) (d : Fin t → Bool) : ℝ :=
  ∑ u : Fin t, if d u then inst.r (inst.typeOf (h u)) else 0

lemma prefixReward_def {t : ℕ} (h : Fin t → S) (d : Fin t → Bool) :
    prefixReward inst h d = ∑ u : Fin t, if d u then inst.r (inst.typeOf (h u)) else 0 := by
  rfl

lemma prefixReward_zero (h : Fin 0 → S) (d : Fin 0 → Bool) :
    prefixReward inst h d = 0 := by
  simp [prefixReward]

lemma prefixReward_snoc {t : ℕ} (h : Fin t → S) (s' : S) (d : Fin t → Bool) (b : Bool) :
    prefixReward inst (Fin.snoc h s') (Fin.snoc d b) =
      prefixReward inst h d + (if b then inst.r (inst.typeOf s') else 0) := by
  rw [prefixReward, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- A feasible causal randomized online policy (`eqn:capacityconstraint`): at period `t < T`, given
observed states `h : Fin (t + 1) → S` and prior decisions `d : Fin t → Bool`, `prob t h d ∈ [0, 1]`
is the conditional probability of serving customer `t`, vanishing whenever remaining capacity is
insufficient. -/
structure RandOnlinePolicy where
  /-- Conditional probability `P(x_t = 1 | s_0..s_t, x_0..x_{t-1})`. -/
  prob : (t : ℕ) → (Fin (t + 1) → S) → (Fin t → Bool) → ℝ
  /-- Lower bound `0 ≤ prob`. -/
  prob_nonneg : ∀ t h d, 0 ≤ prob t h d
  /-- Upper bound `prob ≤ 1`. -/
  prob_le_one : ∀ t h d, prob t h d ≤ 1
  /-- Capacity feasibility (`eqn:capacityconstraint`): cannot serve without sufficient capacity. -/
  prob_eq_zero_of_not_canServe :
    ∀ t < inst.T, ∀ h d,
      ¬ canServe inst (remCap inst (fun u ↦ h u.castSucc) d) (inst.typeOf (h (Fin.last t))) →
        prob t h d = 0

/-- Joint prefix distribution over state paths and policy decisions
`((Fin k → S) × (Fin k → Bool))`. -/
noncomputable def prefixPolicyJointPMF (π : RandOnlinePolicy inst) :
    (k : ℕ) → PMF ((Fin k → S) × (Fin k → Bool))
  | 0 => PMF.pure (Fin.elim0, Fin.elim0)
  | 1 =>
    inst.initDist.bind fun s₀ ↦
      (boolPMF (π.prob 0 (fun _ ↦ s₀) Fin.elim0) (π.prob_nonneg _ _ _)
        (π.prob_le_one _ _ _)).map fun b₀ ↦ ((fun _ ↦ s₀), (fun _ ↦ b₀))
  | k + 2 =>
    (prefixPolicyJointPMF π (k + 1)).bind fun ⟨h, d⟩ ↦
      (inst.trans k (h (Fin.last k))).bind fun s' ↦
        let h' := Fin.snoc h s'
        (boolPMF (π.prob (k + 1) h' d) (π.prob_nonneg _ _ _)
          (π.prob_le_one _ _ _)).map fun b' ↦ (h', Fin.snoc d b')

lemma prefixPolicyJointPMF_zero (π : RandOnlinePolicy inst) :
    prefixPolicyJointPMF inst π 0 = PMF.pure (Fin.elim0, Fin.elim0) := by
  rw [prefixPolicyJointPMF.eq_def]

lemma prefixPolicyJointPMF_one (π : RandOnlinePolicy inst) :
    prefixPolicyJointPMF inst π 1 =
      inst.initDist.bind fun s₀ ↦
        (boolPMF (π.prob 0 (fun _ ↦ s₀) Fin.elim0) (π.prob_nonneg _ _ _)
          (π.prob_le_one _ _ _)).map fun b₀ ↦ ((fun _ ↦ s₀), (fun _ ↦ b₀)) := by
  rw [prefixPolicyJointPMF.eq_def]

lemma prefixPolicyJointPMF_succ_succ (π : RandOnlinePolicy inst) (k : ℕ) :
    prefixPolicyJointPMF inst π (k + 2) =
      (prefixPolicyJointPMF inst π (k + 1)).bind fun ⟨h, d⟩ ↦
        (inst.trans k (h (Fin.last k))).bind fun s' ↦
          let h' := Fin.snoc h s'
          (boolPMF (π.prob (k + 1) h' d) (π.prob_nonneg _ _ _)
            (π.prob_le_one _ _ _)).map fun b' ↦ (h', Fin.snoc d b') := by
  rw [prefixPolicyJointPMF.eq_def]

/-- Joint trajectory-decision distribution `policyJointPMF inst π` on
`(Fin inst.T → S) × (Fin inst.T → Bool)`. -/
noncomputable def policyJointPMF (π : RandOnlinePolicy inst) :
    PMF ((Fin inst.T → S) × (Fin inst.T → Bool)) :=
  prefixPolicyJointPMF inst π inst.T

lemma policyJointPMF_def (π : RandOnlinePolicy inst) :
    policyJointPMF inst π = prefixPolicyJointPMF inst π inst.T := by
  rfl

lemma prefixPolicyJointPMF_map_fst (π : RandOnlinePolicy inst) (k : ℕ) :
    (prefixPolicyJointPMF inst π k).map Prod.fst = prefixPathPMF inst k := by
  induction k with
  | zero =>
    rw [prefixPolicyJointPMF_zero, prefixPathPMF_zero, PMF.pure_map]
  | succ k ih =>
    cases k with
    | zero =>
      rw [prefixPolicyJointPMF_one, prefixPathPMF_one, PMF.map_bind]
      have hconst : ∀ s₀ : S,
          ((boolPMF (π.prob 0 (fun _ ↦ s₀) Fin.elim0)
            (π.prob_nonneg 0 (fun _ ↦ s₀) Fin.elim0)
            (π.prob_le_one 0 (fun _ ↦ s₀) Fin.elim0)).map
              (fun b₀ ↦ ((fun _ : Fin 1 ↦ s₀), (fun _ : Fin 1 ↦ b₀)))).map Prod.fst =
            PMF.pure (fun (_ : Fin 1) ↦ s₀) := fun s₀ ↦ by
        rw [PMF.map_comp]
        exact PMF.map_const _ _
      simp_rw [hconst]
      exact PMF.bind_pure_comp (fun (s : S) (_ : Fin 1) ↦ s) inst.initDist
    | succ k =>
      rw [prefixPolicyJointPMF_succ_succ, prefixPathPMF_succ_succ, PMF.map_bind, ← ih,
        PMF.bind_map]
      congr 1
      funext ⟨h, d⟩
      rw [PMF.map_bind]
      congr 1
      funext s'
      rw [PMF.map_comp]
      exact PMF.map_const _ _

/-- The state marginal of `policyJointPMF inst π` coincides with `pathPMF inst`. -/
theorem policyJointPMF_map_fst (π : RandOnlinePolicy inst) :
    (policyJointPMF inst π).map Prod.fst = pathPMF inst := by
  rw [policyJointPMF, pathPMF_def]
  exact prefixPolicyJointPMF_map_fst inst π inst.T

private lemma prefixPolicyJointPMF_support_capacity (π : RandOnlinePolicy inst) :
    ∀ k ≤ inst.T, ∀ p ∈ (prefixPolicyJointPMF inst π k).support,
      ∀ i : Fin inst.m, consumedCap inst p.1 p.2 i ≤ inst.C i := by
  intro k
  induction k with
  | zero =>
    intro _ ⟨h, d⟩ _ i
    rw [consumedCap_zero]
    exact inst.hC i
  | succ k ih =>
    cases k with
    | zero =>
      intro hkT ⟨h, d⟩ hp i
      rw [prefixPolicyJointPMF_one, PMF.mem_support_bind_iff] at hp
      obtain ⟨s₀, -, hb⟩ := hp
      rw [PMF.mem_support_map_iff] at hb
      obtain ⟨b₀, hb₀, heq⟩ := hb
      have hh : h = fun _ ↦ s₀ := (Prod.ext_iff.mp heq).1.symm
      have hd : d = fun _ ↦ b₀ := (Prod.ext_iff.mp heq).2.symm
      subst hh hd
      rw [consumedCap_def, Fin.sum_univ_one]
      by_cases hbtrue : b₀ = true
      · subst hbtrue
        have hnz : π.prob 0 (fun _ ↦ s₀) Fin.elim0 ≠ 0 :=
          (boolPMF_true_ne_zero (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).mp
            ((PMF.mem_support_iff _ _).mp hb₀)
        have hserve : canServe inst
            (remCap inst (fun u : Fin 0 ↦ s₀) Fin.elim0) (inst.typeOf s₀) := by
          by_contra hnot
          exact hnz (π.prob_eq_zero_of_not_canServe 0 hkT _ _ hnot)
        have hi := (canServe_iff inst).mp hserve i
        simpa [remCap_zero] using hi
      · have hbf : b₀ = false := Bool.eq_false_iff.mpr hbtrue
        subst hbf
        simpa using inst.hC i
    | succ k =>
      intro hkT ⟨h', d'⟩ hp i
      rw [prefixPolicyJointPMF_succ_succ, PMF.mem_support_bind_iff] at hp
      obtain ⟨⟨h, d⟩, hhd, hs'⟩ := hp
      rw [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s', -, hb'⟩ := hs'
      rw [PMF.mem_support_map_iff] at hb'
      obtain ⟨b', hb'supp, heq⟩ := hb'
      have hh : h' = Fin.snoc h s' := (Prod.ext_iff.mp heq).1.symm
      have hd : d' = Fin.snoc d b' := (Prod.ext_iff.mp heq).2.symm
      subst hh hd
      have ih_hd := ih (Nat.le_of_succ_le hkT) (h, d) hhd i
      rw [consumedCap_snoc]
      by_cases hbtrue : b' = true
      · subst hbtrue
        have hnz : π.prob (k + 1) (Fin.snoc h s') d ≠ 0 :=
          (boolPMF_true_ne_zero (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).mp
            ((PMF.mem_support_iff _ _).mp hb'supp)
        have hserve : canServe inst
            (remCap inst (fun u ↦ (Fin.snoc h s' : Fin (k + 2) → S) u.castSucc) d)
            (inst.typeOf ((Fin.snoc h s' : Fin (k + 2) → S) (Fin.last (k + 1)))) := by
          by_contra hnot
          exact hnz (π.prob_eq_zero_of_not_canServe (k + 1) hkT _ _ hnot)
        have hi := (canServe_iff inst).mp hserve i
        simp only [Fin.snoc_castSucc, Fin.snoc_last, remCap_def] at hi
        change reqVal inst (inst.typeOf s') i ≤ inst.C i - consumedCap inst h d i at hi
        have htr : @ite ℝ (true = true) (instDecidableEqBool true true)
            (reqVal inst (inst.typeOf s') i) 0 = reqVal inst (inst.typeOf s') i :=
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot rfl)
        rw [htr]
        linarith
      · have hbf : b' = false := Bool.eq_false_iff.mpr hbtrue
        subst hbf
        simpa using ih_hd

/-- Every sample path and decision realization in the support of `policyJointPMF inst π` satisfies
the capacity constraints `∑_t a_{j(s_t), i} x_t ≤ C_i` (`eqn:capacityconstraint`). -/
theorem policyJointPMF_support_capacity (π : RandOnlinePolicy inst)
    {p : (Fin inst.T → S) × (Fin inst.T → Bool)} (hp : p ∈ (policyJointPMF inst π).support)
    (i : Fin inst.m) :
    consumedCap inst p.1 p.2 i ≤ inst.C i :=
  prefixPolicyJointPMF_support_capacity inst π inst.T le_rfl p hp i

/-- Total collected reward along a sample path `s : Fin T → S` and decisions `x : Fin T → Bool`:
`V^π(I) = ∑_t r_{j(s_t)} · x_t`. -/
noncomputable def pathReward (s : Fin inst.T → S) (x : Fin inst.T → Bool) : ℝ :=
  ∑ t : Fin inst.T, if x t then inst.r (inst.typeOf (s t)) else 0

lemma pathReward_def (s : Fin inst.T → S) (x : Fin inst.T → Bool) :
    pathReward inst s x = ∑ t : Fin inst.T, if x t then inst.r (inst.typeOf (s t)) else 0 := by
  rfl

/-- Expected total reward `𝔼_{I ∼ ℱ}[V^π(I)]` collected by policy `π`. -/
noncomputable def expectedReward [Fintype S] (π : RandOnlinePolicy inst) : ℝ :=
  ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
    (policyJointPMF inst π p).toReal * pathReward inst p.1 p.2

lemma expectedReward_def [Fintype S] (π : RandOnlinePolicy inst) :
    expectedReward inst π =
      ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal * pathReward inst p.1 p.2 := by
  rfl

/-- Conditional expected remaining reward of policy `π` from period `k` onward, given prefix
states `h : Fin (k + 1) → S` and prior decisions `d : Fin k → Bool`. -/
noncomputable def policyValFrom [Fintype S] (π : RandOnlinePolicy inst)
    (k : ℕ) (h : Fin (k + 1) → S) (d : Fin k → Bool) : ℝ :=
  if hk : k < inst.T then
    let q := π.prob k h d
    let s := h (Fin.last k)
    let j := inst.typeOf s
    let contServe :=
      ∑ s' : S, (inst.trans k s s').toReal *
        policyValFrom π (k + 1) (Fin.snoc h s') (Fin.snoc d true)
    let contSkip :=
      ∑ s' : S, (inst.trans k s s').toReal *
        policyValFrom π (k + 1) (Fin.snoc h s') (Fin.snoc d false)
    q * (inst.r j + contServe) + (1 - q) * contSkip
  else 0
termination_by inst.T - k

lemma policyValFrom_of_le [Fintype S] (π : RandOnlinePolicy inst)
    {k : ℕ} (hk : inst.T ≤ k) (h : Fin (k + 1) → S) (d : Fin k → Bool) :
    policyValFrom inst π k h d = 0 := by
  rw [policyValFrom]
  exact dite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma policyValFrom_step [Fintype S] (π : RandOnlinePolicy inst)
    {k : ℕ} (hk : k < inst.T) (h : Fin (k + 1) → S) (d : Fin k → Bool) :
    policyValFrom inst π k h d =
      let q := π.prob k h d
      let s := h (Fin.last k)
      let j := inst.typeOf s
      let contServe := ∑ s' : S, (inst.trans k s s').toReal *
        policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d true)
      let contSkip := ∑ s' : S, (inst.trans k s s').toReal *
        policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d false)
      q * (inst.r j + contServe) + (1 - q) * contSkip := by
  conv_lhs => rw [policyValFrom]
  exact dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

/-- Joint distribution on `(Fin (k + 1) → S) × (Fin k → Bool)` immediately before decision `k`. -/
private noncomputable def preDecisionPMF (π : RandOnlinePolicy inst) :
    (k : ℕ) → PMF ((Fin (k + 1) → S) × (Fin k → Bool))
  | 0 => inst.initDist.map fun s₀ ↦ (fun _ ↦ s₀, Fin.elim0)
  | k + 1 =>
    (prefixPolicyJointPMF inst π (k + 1)).bind fun ⟨h, d⟩ ↦
      (inst.trans k (h (Fin.last k))).map fun s' ↦ (Fin.snoc h s', d)

private lemma prefixPolicyJointPMF_succ_eq_preDecisionPMF (π : RandOnlinePolicy inst) (k : ℕ) :
    prefixPolicyJointPMF inst π (k + 1) =
      (preDecisionPMF inst π k).bind fun q ↦
        (boolPMF (π.prob k q.1 q.2) (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).map
          fun b ↦ (q.1, Fin.snoc q.2 b) := by
  cases k with
  | zero =>
    rw [prefixPolicyJointPMF_one, preDecisionPMF, PMF.bind_map]
    refine congr_arg _ (funext fun s₀ ↦ ?_)
    dsimp [Function.comp]
    refine congr_arg (fun g ↦ PMF.map g _) (funext fun b ↦ ?_)
    refine Prod.ext rfl (funext fun i ↦ ?_)
    rw [Subsingleton.elim i (Fin.last 0)]
    dsimp only []
    rw [Fin.snoc_last]
  | succ k =>
    rw [prefixPolicyJointPMF_succ_succ, preDecisionPMF, PMF.bind_bind]
    refine congr_arg _ (funext fun ⟨h, d⟩ ↦ ?_)
    rw [PMF.bind_map]
    rfl

private lemma sum_toReal_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  simp only [PMF.bind_apply, tsum_fintype]
  have hne : ∀ (a : α) (b : β), p a * q a b ≠ ⊤ := fun a b ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun a _ ↦ hne a _), ENNReal.toReal_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma sum_toReal_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    ∑ b : β, ((p.map g) b).toReal * f b = ∑ a : α, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp, sum_toReal_bind]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  classical
  calc
    ∑ b : β, ((PMF.pure (g a)) b).toReal * f b
      = ∑ b : β, (if b = g a then (1 : ℝ) else 0) * f b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [PMF.pure_apply]
        split_ifs <;> simp
    _ = f (g a) := by simp

private lemma prefixReward_split [Fintype S] (π : RandOnlinePolicy inst) :
    ∀ k ≤ inst.T,
      (if _ : k < inst.T then
        ∑ p : (Fin (k + 1) → S) × (Fin k → Bool),
          (preDecisionPMF inst π k p).toReal * policyValFrom inst π k p.1 p.2
      else 0) +
      ∑ p : (Fin k → S) × (Fin k → Bool),
          (prefixPolicyJointPMF inst π k p).toReal * prefixReward inst p.1 p.2 =
        expectedReward inst π := by
  classical
  intro k hk
  induction d : inst.T - k generalizing k with
  | zero =>
    have hkT : k = inst.T := le_antisymm hk (Nat.sub_eq_zero_iff_le.mp d)
    subst hkT
    simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
    rfl
  | succ m ih =>
    have hklt : k < inst.T := by omega
    have hkd : inst.T - (k + 1) = m := by omega
    have ih_next := ih (k + 1) hklt hkd
    have hexpand :
        ∑ p : (Fin (k + 1) → S) × (Fin (k + 1) → Bool),
          (prefixPolicyJointPMF inst π (k + 1) p).toReal * prefixReward inst p.1 p.2 =
        ∑ p : (Fin k → S) × (Fin k → Bool),
          (prefixPolicyJointPMF inst π k p).toReal * prefixReward inst p.1 p.2 +
        ∑ q : (Fin (k + 1) → S) × (Fin k → Bool),
          (preDecisionPMF inst π k q).toReal *
            (π.prob k q.1 q.2 * inst.r (inst.typeOf (q.1 (Fin.last k)))) := by
      rw [prefixPolicyJointPMF_succ_eq_preDecisionPMF, sum_toReal_bind]
      have hmap_inner : ∀ q : (Fin (k + 1) → S) × (Fin k → Bool),
          ∑ b' : (Fin (k + 1) → S) × (Fin (k + 1) → Bool),
            (((boolPMF (π.prob k q.1 q.2) (π.prob_nonneg _ _ _)
                (π.prob_le_one _ _ _)).map (fun b ↦ (q.1, Fin.snoc q.2 b))) b').toReal *
              prefixReward inst b'.1 b'.2 =
          prefixReward inst (fun u ↦ q.1 u.castSucc) q.2 +
            π.prob k q.1 q.2 * inst.r (inst.typeOf (q.1 (Fin.last k))) := by
        intro ⟨h, d⟩
        rw [sum_toReal_map]
        have hsnoc : h = Fin.snoc (fun u : Fin k ↦ h u.castSucc) (h (Fin.last k)) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        have hpr_b : ∀ b : Bool, prefixReward inst h (Fin.snoc d b) =
            prefixReward inst (fun u : Fin k ↦ h u.castSucc) d +
              if b then inst.r (inst.typeOf (h (Fin.last k))) else 0 := fun b ↦ by
          conv_lhs => rw [hsnoc, prefixReward_snoc]
        simp_rw [hpr_b]
        rw [Fintype.sum_bool, boolPMF_true, boolPMF_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      simp_rw [hmap_inner, mul_add, Finset.sum_add_distrib]
      congr 1
      cases k with
      | zero =>
        rw [prefixPolicyJointPMF_zero, preDecisionPMF, sum_toReal_map]
        have hz1 : ∀ s₀ : S,
            (inst.initDist s₀).toReal *
              prefixReward inst (fun u : Fin 0 ↦ (fun _ ↦ s₀) u.castSucc) Fin.elim0 = 0 :=
          fun s₀ ↦ by rw [prefixReward_zero, mul_zero]
        have hz2 : ∑ p : (Fin 0 → S) × (Fin 0 → Bool),
            ((PMF.pure (Fin.elim0, Fin.elim0)) p).toReal * prefixReward inst p.1 p.2 = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [prefixReward_zero, mul_zero]
        rw [Finset.sum_eq_zero (fun s₀ _ ↦ hz1 s₀), hz2]
      | succ k' =>
        rw [preDecisionPMF, sum_toReal_bind]
        refine Finset.sum_congr rfl fun ⟨h, d⟩ _ ↦ ?_
        rw [sum_toReal_map]
        have hcast : ∀ s' : S,
            prefixReward inst (fun u : Fin (k' + 1) ↦ (Fin.snoc h s' : Fin (k' + 2) → S)
              u.castSucc) d = prefixReward inst h d := by
          intro s'
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [Fin.snoc_castSucc]
        simp_rw [hcast, ← Finset.sum_mul]
        have hsum1 : ∑ s' : S, (inst.trans k' (h (Fin.last k')) s').toReal = 1 :=
          PMF.sum_toReal_eq_one _
        rw [hsum1, one_mul]
    rw [hexpand] at ih_next
    have hcont :
        (if hlt : k + 1 < inst.T then
          ∑ p : (Fin (k + 2) → S) × (Fin (k + 1) → Bool),
            (preDecisionPMF inst π (k + 1) p).toReal * policyValFrom inst π (k + 1) p.1 p.2
        else 0) +
        ∑ q : (Fin (k + 1) → S) × (Fin k → Bool),
          (preDecisionPMF inst π k q).toReal *
            (π.prob k q.1 q.2 * inst.r (inst.typeOf (q.1 (Fin.last k)))) =
        ∑ q : (Fin (k + 1) → S) × (Fin k → Bool),
          (preDecisionPMF inst π k q).toReal * policyValFrom inst π k q.1 q.2 := by
      have hterm1 :
          (if hlt : k + 1 < inst.T then
            ∑ p : (Fin (k + 2) → S) × (Fin (k + 1) → Bool),
              (preDecisionPMF inst π (k + 1) p).toReal * policyValFrom inst π (k + 1) p.1 p.2
          else 0) =
          ∑ q : (Fin (k + 1) → S) × (Fin k → Bool),
            (preDecisionPMF inst π k q).toReal *
              (π.prob k q.1 q.2 * ∑ s' : S, (inst.trans k (q.1 (Fin.last k)) s').toReal *
                policyValFrom inst π (k + 1) (Fin.snoc q.1 s') (Fin.snoc q.2 true) +
              (1 - π.prob k q.1 q.2) * ∑ s' : S, (inst.trans k (q.1 (Fin.last k)) s').toReal *
                policyValFrom inst π (k + 1) (Fin.snoc q.1 s') (Fin.snoc q.2 false)) := by
        by_cases hlt : k + 1 < inst.T
        · rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
          have hpre_rw : preDecisionPMF inst π (k + 1) =
              (preDecisionPMF inst π k).bind fun q ↦
                (boolPMF (π.prob k q.1 q.2) (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).bind
                  fun b ↦ (inst.trans k (q.1 (Fin.last k))).map
                    fun s' ↦ (Fin.snoc q.1 s', Fin.snoc q.2 b) := by
            rw [preDecisionPMF, prefixPolicyJointPMF_succ_eq_preDecisionPMF, PMF.bind_bind]
            refine congr_arg _ (funext fun q ↦ ?_)
            rw [PMF.bind_map]
            rfl
          rw [hpre_rw, sum_toReal_bind]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1
          rw [sum_toReal_bind]
          have htrue := sum_toReal_map (inst.trans k (q.1 (Fin.last k)))
            (fun s' ↦ (Fin.snoc q.1 s', Fin.snoc q.2 true))
            (fun p ↦ policyValFrom inst π (k + 1) p.1 p.2)
          have hfalse := sum_toReal_map (inst.trans k (q.1 (Fin.last k)))
            (fun s' ↦ (Fin.snoc q.1 s', Fin.snoc q.2 false))
            (fun p ↦ policyValFrom inst π (k + 1) p.1 p.2)
          rw [Fintype.sum_bool, boolPMF_true, boolPMF_false, htrue, hfalse]
        · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]
          have hTle : inst.T ≤ k + 1 := not_lt.mp hlt
          symm
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hz1 : ∀ s', policyValFrom inst π (k + 1) (Fin.snoc q.1 s')
              (Fin.snoc q.2 true) = 0 := fun s' ↦ policyValFrom_of_le inst π hTle _ _
          have hz2 : ∀ s', policyValFrom inst π (k + 1) (Fin.snoc q.1 s')
              (Fin.snoc q.2 false) = 0 := fun s' ↦ policyValFrom_of_le inst π hTle _ _
          simp [hz1, hz2]
      rw [hterm1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [policyValFrom_step inst π hklt]
      ring
    rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hklt))]
    linarith [ih_next, hcont]

/-- Decomposition of `expectedReward inst π` in terms of period-`0` conditional expected value
`policyValFrom inst π 0`. -/
theorem expectedReward_eq_sum_policyValFrom_zero [Fintype S] (π : RandOnlinePolicy inst) :
    expectedReward inst π =
      ∑ s : S, (inst.initDist s).toReal *
        policyValFrom inst π 0 (fun _ ↦ s) Fin.elim0 := by
  have hsplit := prefixReward_split inst π 0 (Nat.zero_le inst.T)
  by_cases hT : 0 < inst.T
  · rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hT))] at hsplit
    have hpref0 :
        ∑ p : (Fin 0 → S) × (Fin 0 → Bool),
          (prefixPolicyJointPMF inst π 0 p).toReal * prefixReward inst p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [prefixReward_zero, mul_zero]
    rw [hpref0, add_zero] at hsplit
    rw [← hsplit, preDecisionPMF, sum_toReal_map]
  · have hT0 : inst.T = 0 := Nat.eq_zero_of_not_pos hT
    have hz : expectedReward inst π = 0 := by
      rw [expectedReward_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpr : pathReward inst p.1 p.2 = 0 := by
        rw [pathReward_def]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        exfalso; exact Fin.elim0 (hT0 ▸ t)
      rw [hpr, mul_zero]
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [policyValFrom_of_le inst π hT0.le, mul_zero]

/-- Dynamic programming value-to-go `V^*_t(c, s)` (`eqn:backward`), defined by backward
induction from `k = inst.T` down to `k = 0`. -/
noncomputable def dpVal [Fintype S] (k : ℕ) (c : Fin inst.m → ℝ) (s : S) : ℝ := by
  classical
  exact if hk : k < inst.T then
    let contSkip := ∑ s' : S, (inst.trans k s s').toReal * dpVal (k + 1) c s'
    let j := inst.typeOf s
    let contServe :=
      inst.r j + ∑ s' : S, (inst.trans k s s').toReal * dpVal (k + 1) (consumeCap inst c j) s'
    max (if canServe inst c j then contServe else 0) contSkip
  else 0
termination_by inst.T - k

lemma dpVal_of_le [Fintype S] {k : ℕ} (hk : inst.T ≤ k) (c : Fin inst.m → ℝ) (s : S) :
    dpVal inst k c s = 0 := by
  rw [dpVal]
  exact dite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma dpVal_step [Fintype S] {k : ℕ} (hk : k < inst.T) (c : Fin inst.m → ℝ) (s : S) :
    dpVal inst k c s =
      let contSkip := ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) c s'
      let j := inst.typeOf s
      let contServe :=
        inst.r j +
          ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) (consumeCap inst c j) s'
      max (@ite ℝ (canServe inst c j) (Classical.propDecidable _) contServe 0) contSkip := by
  classical
  conv_lhs => rw [dpVal]
  exact dite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

/-- Backward DP value-to-go is always nonnegative: `0 ≤ V^*_t(c, s)`. -/
lemma dpVal_nonneg [Fintype S] (k : ℕ) (c : Fin inst.m → ℝ) (s : S) :
    0 ≤ dpVal inst k c s := by
  induction d : inst.T - k generalizing k c s with
  | zero =>
    rw [dpVal_of_le inst (Nat.sub_eq_zero_iff_le.mp d)]
  | succ m ih =>
    have hk : k < inst.T := by omega
    rw [dpVal_step inst hk]
    have hcont : 0 ≤ ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) c s' := by
      refine Finset.sum_nonneg fun s' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (ih (k + 1) c s' (by omega))
    exact le_max_of_le_right hcont

private lemma remCap_snoc_step {k : ℕ} (h : Fin (k + 1) → S) (s' : S) (d : Fin k → Bool)
    (b : Bool) :
    remCap inst (fun u : Fin (k + 1) ↦ (Fin.snoc h s' : Fin (k + 2) → S) u.castSucc)
      (Fin.snoc d b) =
      if b then consumeCap inst (remCap inst (fun u ↦ h u.castSucc) d)
        (inst.typeOf (h (Fin.last k)))
      else remCap inst (fun u ↦ h u.castSucc) d := by
  have heq : (fun u : Fin (k + 1) ↦ (Fin.snoc h s' : Fin (k + 2) → S) u.castSucc) = h := by
    ext u; simp [Fin.snoc_castSucc]
  have hsnoc : h = Fin.snoc (fun u : Fin k ↦ h u.castSucc) (h (Fin.last k)) := by
    ext u; refine Fin.lastCases ?_ (fun v ↦ ?_) u <;> simp
  rw [heq]
  cases b with
  | true =>
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
    conv_lhs => rw [hsnoc, remCap_snoc_true]
  | false =>
    rw [ite_eq_right_iff.mpr (fun hn ↦ (Bool.false_ne_true hn).elim)]
    conv_lhs => rw [hsnoc, remCap_snoc_false]

private lemma policyValFrom_le_dpVal [Fintype S] (π : RandOnlinePolicy inst) :
    ∀ k h d, policyValFrom inst π k h d ≤ dpVal inst k (remCap inst (fun u ↦ h u.castSucc) d)
      (h (Fin.last k)) := by
  classical
  intro k
  induction m : inst.T - k generalizing k with
  | zero =>
    intro h d
    have hk : inst.T ≤ k := Nat.sub_eq_zero_iff_le.mp m
    rw [policyValFrom_of_le inst π hk, dpVal_of_le inst hk]
  | succ r ih =>
    intro h d
    have hk : k < inst.T := by omega
    rw [policyValFrom_step inst π hk, dpVal_step inst hk]
    set q := π.prob k h d
    set s := h (Fin.last k)
    set j := inst.typeOf s
    set c := remCap inst (fun u ↦ h u.castSucc) d
    have hq0 : 0 ≤ q := π.prob_nonneg k h d
    have hq1 : q ≤ 1 := π.prob_le_one k h d
    have hskip_le :
        (∑ s' : S, (inst.trans k s s').toReal *
          policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d false)) ≤
        ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) c s' :=
      Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (by
        have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d false)
        have hrc := remCap_snoc_step inst h s' d false
        rw [Fin.snoc_last, hrc] at h1
        simpa [c] using h1) ENNReal.toReal_nonneg
    have hserve_le :
        inst.r j + (∑ s' : S, (inst.trans k s s').toReal *
          policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d true)) ≤
        inst.r j + ∑ s' : S, (inst.trans k s s').toReal *
          dpVal inst (k + 1) (consumeCap inst c j) s' :=
      add_le_add_right (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (by
        have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d true)
        have hrc := remCap_snoc_step inst h s' d true
        rw [Fin.snoc_last, hrc] at h1
        simpa [c, j, s] using h1) ENNReal.toReal_nonneg) _
    dsimp only []
    by_cases hcs : canServe inst c j
    · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        (fun hnot ↦ False.elim (hnot hcs))]
      set M := max
        (inst.r j + ∑ s' : S, (inst.trans k s s').toReal *
          dpVal inst (k + 1) (consumeCap inst c j) s')
        (∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) c s')
      have ha : inst.r j + (∑ s' : S, (inst.trans k s s').toReal *
          policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d true)) ≤ M :=
        hserve_le.trans (le_max_left _ _)
      have hb : (∑ s' : S, (inst.trans k s s').toReal *
          policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d false)) ≤ M :=
        hskip_le.trans (le_max_right _ _)
      calc
        q * (inst.r j + ∑ s' : S, (inst.trans k s s').toReal *
            policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d true)) +
          (1 - q) * ∑ s' : S, (inst.trans k s s').toReal *
            policyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d false)
          ≤ q * M + (1 - q) * M :=
            add_le_add (mul_le_mul_of_nonneg_left ha hq0)
              (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq1))
        _ = M := by ring
    · have hqzero : q = 0 := π.prob_eq_zero_of_not_canServe k hk h d hcs
      rw [hqzero, zero_mul, zero_add, sub_zero, one_mul,
        @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          (fun hyes ↦ False.elim (hcs hyes))]
      exact hskip_le.trans (le_max_right _ _)

/-- Verification inequality: every causal randomized online policy collects at most the expected
period-`0` DP value `∑_s p_1(s) V^*_1(C, s)`. -/
theorem expectedReward_le_dpVal [Fintype S] (π : RandOnlinePolicy inst) :
    expectedReward inst π ≤ ∑ s : S, (inst.initDist s).toReal * dpVal inst 0 inst.C s := by
  rw [expectedReward_eq_sum_policyValFrom_zero]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have h1 := policyValFrom_le_dpVal inst π 0 (fun _ ↦ s) Fin.elim0
  simpa [remCap_zero] using h1

/-- An optimal deterministic greedy DP policy achieving `dpVal inst 0 inst.C` (`eqn:optimal`). -/
noncomputable def dpGreedyPolicy [Fintype S] : RandOnlinePolicy inst where
  prob k h d := by
    classical
    let c := remCap inst (fun u ↦ h u.castSucc) d
    let s := h (Fin.last k)
    let j := inst.typeOf s
    let contServe :=
      inst.r j + ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) (consumeCap inst c j) s'
    let contSkip :=
      ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) c s'
    exact @ite ℝ (k < inst.T ∧ canServe inst c j ∧ contSkip ≤ contServe)
      (Classical.propDecidable _) 1 0
  prob_nonneg _ _ _ := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_le_one _ _ _ := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_eq_zero_of_not_canServe k _ h d hcs := by
    classical
    dsimp only []
    exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
      fun hcond ↦ False.elim (hcs hcond.2.1)

private lemma dpGreedy_policyValFrom_eq [Fintype S] :
    ∀ k h d,
      policyValFrom inst (dpGreedyPolicy inst) k h d =
        dpVal inst k (remCap inst (fun u ↦ h u.castSucc) d) (h (Fin.last k)) := by
  classical
  intro k
  induction m : inst.T - k generalizing k with
  | zero =>
    intro h d
    have hk : inst.T ≤ k := Nat.sub_eq_zero_iff_le.mp m
    rw [policyValFrom_of_le inst _ hk, dpVal_of_le inst hk]
  | succ r ih =>
    intro h d
    have hk : k < inst.T := by omega
    rw [policyValFrom_step inst _ hk, dpVal_step inst hk]
    set s := h (Fin.last k)
    set j := inst.typeOf s
    set c := remCap inst (fun u ↦ h u.castSucc) d
    have hih_serve : ∀ s' : S,
        policyValFrom inst (dpGreedyPolicy inst) (k + 1) (Fin.snoc h s') (Fin.snoc d true) =
          dpVal inst (k + 1) (consumeCap inst c j) s' := fun s' ↦ by
      have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d true)
      have hrc := remCap_snoc_step inst h s' d true
      rw [Fin.snoc_last, hrc] at h1
      simpa [c, j, s] using h1
    have hih_skip : ∀ s' : S,
        policyValFrom inst (dpGreedyPolicy inst) (k + 1) (Fin.snoc h s') (Fin.snoc d false) =
          dpVal inst (k + 1) c s' := fun s' ↦ by
      have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d false)
      have hrc := remCap_snoc_step inst h s' d false
      rw [Fin.snoc_last, hrc] at h1
      simpa [c] using h1
    simp_rw [hih_serve, hih_skip]
    set contServe :=
      inst.r j + ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) (consumeCap inst c j) s'
    set contSkip :=
      ∑ s' : S, (inst.trans k s s').toReal * dpVal inst (k + 1) c s'
    have hskip_nn : 0 ≤ contSkip := Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (dpVal_nonneg inst (k + 1) c s')
    dsimp [dpGreedyPolicy]
    split_ifs with hcond hcs hcs'
    · rw [one_mul, sub_self, zero_mul, add_zero, max_eq_left hcond.2.2]
    · exact False.elim (hcs hcond.2.1)
    · have hgt : contServe ≤ contSkip := by
        by_contra hlt
        exact hcond ⟨hk, hcs', le_of_not_ge hlt⟩
      rw [zero_mul, zero_add, sub_zero, one_mul, max_eq_right hgt]
    · rw [zero_mul, zero_add, sub_zero, one_mul, max_eq_right hskip_nn]

/-- Optimality of `dpGreedyPolicy inst`: its expected reward equals the backward-induction DP
value `∑_s p_1(s) V^*_1(C, s)` (`eqn:optimal`). -/
theorem dpGreedy_expectedReward_eq_dpVal [Fintype S] :
    expectedReward inst (dpGreedyPolicy inst) =
      ∑ s : S, (inst.initDist s).toReal * dpVal inst 0 inst.C s := by
  rw [expectedReward_eq_sum_policyValFrom_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have h1 := dpGreedy_policyValFrom_eq inst 0 (fun _ ↦ s) Fin.elim0
  simpa [remCap_zero] using h1

/-- Expected total reward `OPT = 𝔼[V^{π*}(I)]` collected by an optimal online policy
(`eqn:optimal`). -/
noncomputable def optReward [Fintype S] : ℝ :=
  ∑ s : S, (inst.initDist s).toReal * dpVal inst 0 inst.C s

lemma optReward_def [Fintype S] :
    optReward inst = ∑ s : S, (inst.initDist s).toReal * dpVal inst 0 inst.C s := by
  rfl

lemma expectedReward_le_optReward [Fintype S] (π : RandOnlinePolicy inst) :
    expectedReward inst π ≤ optReward inst :=
  expectedReward_le_dpVal inst π

lemma dpGreedy_expectedReward_eq_optReward [Fintype S] :
    expectedReward inst (dpGreedyPolicy inst) = optReward inst :=
  dpGreedy_expectedReward_eq_dpVal inst

/-- Approximation ratio of a family of policies parameterized by Markov arrival laws
`(initDist, trans)` over all non-degenerate (`0 < optReward`) instances on a fixed
product-reward-capacity skeleton (`eqn:regret`). -/
noncomputable def approxRatio {S : Type*} [Fintype S] (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (typeOf : S → Fin n)
    (policy : ∀ (initDist : PMF S) (trans : ℕ → S → PMF S),
      RandOnlinePolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩) : ℝ :=
  sInf { q : ℝ | ∃ p : PMF S × (ℕ → S → PMF S),
    0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ ∧
    q = expectedReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ (policy p.1 p.2) /
      optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ }

lemma approxRatio_def {S : Type*} [Fintype S] (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (typeOf : S → Fin n)
    (policy : ∀ (initDist : PMF S) (trans : ℕ → S → PMF S),
      RandOnlinePolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩) :
    approxRatio T m n C hC r a typeOf policy =
      sInf { q : ℝ | ∃ p : PMF S × (ℕ → S → PMF S),
        0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ ∧
        q = expectedReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ (policy p.1 p.2) /
          optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ } := by
  rfl

lemma le_approxRatio {S : Type*} [Fintype S] (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (typeOf : S → Fin n)
    (policy : ∀ (initDist : PMF S) (trans : ℕ → S → PMF S),
      RandOnlinePolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩)
    (hne : ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩)
    {c : ℝ}
    (hc : ∀ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ →
      c * optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ ≤
        expectedReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ (policy p.1 p.2)) :
    c ≤ approxRatio T m n C hC r a typeOf policy := by
  rw [approxRatio_def]
  obtain ⟨p₀, hp₀⟩ := hne
  refine le_csInf ⟨_, p₀, hp₀, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (le_div_iff₀ hp).mpr (hc p hp)

lemma approxRatio_le_one {S : Type*} [Fintype S] (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (typeOf : S → Fin n)
    (policy : ∀ (initDist : PMF S) (trans : ℕ → S → PMF S),
      RandOnlinePolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩)
    (hne : ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩)
    (hbdd : BddBelow { q : ℝ | ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ ∧
      q = expectedReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ (policy p.1 p.2) /
        optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ }) :
    approxRatio T m n C hC r a typeOf policy ≤ 1 := by
  rw [approxRatio_def]
  obtain ⟨p₀, hp₀⟩ := hne
  refine (csInf_le hbdd ⟨p₀, hp₀, rfl⟩).trans ?_
  exact (div_le_one hp₀).mpr (expectedReward_le_optReward _ _)

/-- The optimal DP greedy policy achieves exact approximation ratio `1` (`approxRatio = 1`)
whenever the skeleton admits at least one positive-`OPT` arrival instance. -/
theorem approxRatio_dpGreedyPolicy_eq_one {S : Type*} [Fintype S] (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (typeOf : S → Fin n)
    (hne : ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩) :
    approxRatio T m n C hC r a typeOf
      (fun initDist trans ↦ dpGreedyPolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩) =
      1 := by
  have hge : 1 ≤ approxRatio T m n C hC r a typeOf
      (fun initDist trans ↦ dpGreedyPolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩) :=
    le_approxRatio T m n C hC r a typeOf _ hne fun p _ ↦ by
      rw [one_mul, dpGreedy_expectedReward_eq_optReward]
  have hbdd : BddBelow { q : ℝ | ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ ∧
      q = expectedReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩
          (dpGreedyPolicy ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩) /
        optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ } :=
    ⟨1, fun _ ⟨p, hp, hq⟩ ↦ by
      rw [hq, dpGreedy_expectedReward_eq_optReward, div_self hp.ne']⟩
  exact le_antisymm (approxRatio_le_one T m n C hC r a typeOf _ hne hbdd) hge

end PoliciesAndDP

attribute [nolint defsWithUnderscore]
  boolPMF consumedCap remCap prefixReward RandOnlinePolicy.prob prefixPolicyJointPMF
  policyJointPMF pathReward expectedReward policyValFrom dpVal dpGreedyPolicy optReward
  approxRatio

end Papers.arxiv_2305_05829
