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

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2305_05829.DynamicProgram

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Approximation LP Upper Bound and Approximate DP Heuristics

This module formalizes the linear programming upper bound on the optimal online policy (Section 3
and Appendix B, `lp:DP`, `eqn:approximate`, `lp:ADP`, and Lemma `lem:LPupperbound`) together with
the approximate DP heuristics (Section 7.1, Algorithm `alg:linearADP` and general basis-function
approximation `eqn:100501`–`eqn:100504`) of Jiashuo Jiang's *"Constant Approximation for Network
Revenue Management with Markovian-Correlated Customer Arrivals"* (`arXiv:2305.05829v1`):

1. **Exact DP LP (`lp:DP`)**: `IsDPFeasible`, `dpObj`, `dpLPVal`, and exact equality
   `dpLPVal_eq_optReward` (`∑_s p_1(s) V_1(C, s) = OPT`).
2. **Linear value-function approximation (`eqn:approximate`) and relaxed LP (`lp:ADP`)**:
   `linApproxVal`, `posPart`, `IsADPFeasible`, `adpObj`, `adpLPVal`, exact reformulation via
   slack variables `ξ_t(s), η_{t,i}(s) ≥ 0` on canonical `LinearProgramming.IsIneqPrimalFeasible`,
   and existence of an optimal solution (`exists_isADPFeasible_adpObj_eq_adpLPVal`).
3. **Upper-bound guarantee (`lem:LPupperbound`)**: intermediate linear-relaxation constraints
   (`eqn:042510`–`eqn:042512`), pointwise comparison `dpVal_le_linApproxVal` on `0 ≤ c ≤ C`, and
   `optReward_le_adpLPVal` (`𝔼[V^{π*}(I)] ≤ V̂*`).
4. **Approximate DP heuristics (`alg:linearADP`)**: linear-ADP greedy policy `linearADPPolicy`
   (`eqn:100501`, `eqn:100504`), general basis-function approximation `basisApproxVal`
   (`eqn:100502`), basis greedy policy `basisADPPolicy` (`eqn:100503`), and exact specialization
   recovery when `K = m` and `φ_i(c) = c_i`.

## Main declarations

* `Papers.arxiv_2305_05829.IsDPFeasible`, `Papers.arxiv_2305_05829.dpObj`,
  `Papers.arxiv_2305_05829.dpLPVal`, `Papers.arxiv_2305_05829.dpLPVal_eq_optReward`.
* `Papers.arxiv_2305_05829.posPart`, `Papers.arxiv_2305_05829.linApproxVal`,
  `Papers.arxiv_2305_05829.IsADPFeasible`, `Papers.arxiv_2305_05829.adpObj`,
  `Papers.arxiv_2305_05829.adpLPVal`.
* `Papers.arxiv_2305_05829.adpMatrix`, `Papers.arxiv_2305_05829.adpRHS`,
  `Papers.arxiv_2305_05829.adpCost`,
  `Papers.arxiv_2305_05829.adpLPVal_eq_sInf_ineqPrimal`,
  `Papers.arxiv_2305_05829.exists_isADPFeasible_adpObj_eq_adpLPVal`.
* `Papers.arxiv_2305_05829.dpVal_le_linApproxVal`,
  `Papers.arxiv_2305_05829.optReward_le_adpObj`,
  `Papers.arxiv_2305_05829.optReward_le_adpLPVal`,
  `Papers.arxiv_2305_05829.expectedReward_le_adpLPVal`.
* `Papers.arxiv_2305_05829.linearADPPolicy`, `Papers.arxiv_2305_05829.basisApproxVal`,
  `Papers.arxiv_2305_05829.basisADPPolicy`,
  `Papers.arxiv_2305_05829.basisADPPolicy_coord_eq_linearADPPolicy`.

## Source correspondence

* Equations `lp:DP`, `const:DP1`, `const:DP2`: `IsDPFeasible`, `dpObj`, `dpLPVal`,
  `dpLPVal_eq_optReward`.
* Equation `eqn:approximate`: `linApproxVal`.
* Equations `lp:ADP`, `Ob:ADP`, `const:ADP` and slack LP reformulation: `IsADPFeasible`, `adpObj`,
  `adpLPVal`, `adpMatrix`, `adpLPVal_eq_sInf_ineqPrimal`,
  `exists_isADPFeasible_adpObj_eq_adpLPVal`.
* Lemma 1 (`lem:LPupperbound`) and Appendix B (`eqn:042510`–`eqn:042513`): `IsLinRelaxFeasible`,
  `isLinRelaxFeasible_of_isADPFeasible`, `dpVal_le_linApproxVal`, `optReward_le_adpLPVal`.
* Section 7.1 (`alg:linearADP`, `eqn:100501`–`eqn:100504`): `linearADPPolicy`, `basisApproxVal`,
  `basisADPPolicy`, `basisADPPolicy_coord_eq_linearADPPolicy`.

## Formalization Notes

None for Lemma 1 (`lem:LPupperbound`) or Algorithm `alg:linearADP` (with the standard physical
capacity domain `0 ≤ c_i ≤ C_i` made explicit in `IsDPFeasible` and `IsLinRelaxFeasible` via
`InCapRange`).
-/

public section

open LinearProgramming
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_05829

/-! ### 1. Exact Dynamic Programming LP (`lp:DP`) -/

section ExactDPLP

variable {S : Type*} (inst : NRMInstance S)

/-- Positive-part operator `[x]^+ = max x 0`. -/
noncomputable def posPart (x : ℝ) : ℝ :=
  max x 0

lemma posPart_def (x : ℝ) : posPart x = max x 0 := by
  rfl

@[simp, grind =]
lemma posPart_apply (x : ℝ) : posPart x = max x 0 := by
  rfl

lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

lemma le_posPart (x : ℝ) : x ≤ posPart x :=
  le_max_left x 0

lemma posPart_le_iff {x y : ℝ} : posPart x ≤ y ↔ x ≤ y ∧ 0 ≤ y :=
  max_le_iff

/-- Valid remaining capacity domain `0 ≤ c_i ≤ C_i` reachable by feasible online policies. -/
def InCapRange (c : Fin inst.m → ℝ) : Prop :=
  ∀ i : Fin inst.m, 0 ≤ c i ∧ c i ≤ inst.C i

lemma inCapRange_def (c : Fin inst.m → ℝ) :
    InCapRange inst c = ∀ i : Fin inst.m, 0 ≤ c i ∧ c i ≤ inst.C i := by
  rfl

@[simp, grind =]
lemma inCapRange_iff {c : Fin inst.m → ℝ} :
    InCapRange inst c ↔ ∀ i : Fin inst.m, 0 ≤ c i ∧ c i ≤ inst.C i := by
  rfl

lemma inCapRange_init : InCapRange inst inst.C :=
  fun i ↦ ⟨inst.hC i, le_rfl⟩

lemma inCapRange_consumeCap {c : Fin inst.m → ℝ} {j : Fin inst.n}
    (hc : InCapRange inst c) (hcs : canServe inst c j) :
    InCapRange inst (consumeCap inst c j) :=
  fun i ↦ ⟨consumeCap_nonneg inst hcs i, (consumeCap_le inst i).trans (hc i).2⟩

variable [Fintype S]

/-- Feasibility in the exact DP LP (`lp:DP`, `const:DP1`, `const:DP2`) over reachable capacity
vectors `0 ≤ c ≤ C`, with terminal boundary `V_t = 0` for `t ≥ T`. -/
def IsDPFeasible (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) : Prop :=
  (∀ t, inst.T ≤ t → ∀ c s, V t c s = 0) ∧
  (∀ t < inst.T, ∀ c, InCapRange inst c → ∀ s,
    0 ≤ V t c s ∧
    (∑ s' : S, (inst.trans t s s').toReal * V (t + 1) c s' ≤ V t c s) ∧
    (canServe inst c (inst.typeOf s) →
      inst.r (inst.typeOf s) +
        ∑ s' : S, (inst.trans t s s').toReal *
          V (t + 1) (consumeCap inst c (inst.typeOf s)) s' ≤ V t c s))

lemma isDPFeasible_def (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) :
    IsDPFeasible inst V =
      ((∀ t, inst.T ≤ t → ∀ c s, V t c s = 0) ∧
      (∀ t < inst.T, ∀ c, InCapRange inst c → ∀ s,
        0 ≤ V t c s ∧
        (∑ s' : S, (inst.trans t s s').toReal * V (t + 1) c s' ≤ V t c s) ∧
        (canServe inst c (inst.typeOf s) →
          inst.r (inst.typeOf s) +
            ∑ s' : S, (inst.trans t s s').toReal *
              V (t + 1) (consumeCap inst c (inst.typeOf s)) s' ≤ V t c s))) := by
  rfl

/-- Objective value `∑_s p_1(s) V_1(C, s)` of `lp:DP`. -/
noncomputable def dpObj (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) : ℝ :=
  ∑ s : S, (inst.initDist s).toReal * V 0 inst.C s

lemma dpObj_def (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) :
    dpObj inst V = ∑ s : S, (inst.initDist s).toReal * V 0 inst.C s := by
  rfl

/-- Optimal objective value of `lp:DP`. -/
noncomputable def dpLPVal : ℝ :=
  sInf (dpObj inst '' {V | IsDPFeasible inst V})

lemma dpLPVal_def : dpLPVal inst = sInf (dpObj inst '' {V | IsDPFeasible inst V}) := by
  rfl

lemma isDPFeasible_dpVal : IsDPFeasible inst (dpVal inst) := by
  classical
  refine ⟨fun t ht c s ↦ dpVal_of_le inst ht c s, fun t ht c _ s ↦ ?_⟩
  refine ⟨dpVal_nonneg inst t c s, ?_, fun hcs ↦ ?_⟩
  · rw [dpVal_step inst ht]
    exact le_max_right _ _
  · rw [dpVal_step inst ht]
    dsimp only []
    rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
      (fun hn ↦ False.elim (hn hcs))]
    exact le_max_left _ _

lemma dpVal_le_of_isDPFeasible {V : ℕ → (Fin inst.m → ℝ) → S → ℝ}
    (hV : IsDPFeasible inst V) :
    ∀ t, ∀ c, InCapRange inst c → ∀ s, dpVal inst t c s ≤ V t c s := by
  classical
  intro t
  induction d : inst.T - t generalizing t with
  | zero =>
    intro c _ s
    have ht : inst.T ≤ t := Nat.sub_eq_zero_iff_le.mp d
    rw [dpVal_of_le inst ht, hV.1 t ht c s]
  | succ r ih =>
    intro c hc s
    have ht : t < inst.T := by omega
    obtain ⟨hVnn, hskip, hserve⟩ := hV.2 t ht c hc s
    rw [dpVal_step inst ht]
    dsimp only []
    refine max_le ?_ ?_
    · by_cases hcs : canServe inst c (inst.typeOf s)
      · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          (fun hn ↦ False.elim (hn hcs))]
        have hc' := inCapRange_consumeCap inst hc hcs
        have hsum :
            (∑ s' : S, (inst.trans t s s').toReal *
              dpVal inst (t + 1) (consumeCap inst c (inst.typeOf s)) s') ≤
            ∑ s' : S, (inst.trans t s s').toReal *
              V (t + 1) (consumeCap inst c (inst.typeOf s)) s' :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (ih (t + 1) (by omega) _ hc' s') ENNReal.toReal_nonneg
        linarith [hserve hcs]
      · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          (fun hy ↦ False.elim (hcs hy))]
        exact hVnn
    · exact (Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (ih (t + 1) (by omega) c hc s') ENNReal.toReal_nonneg).trans hskip

/-- Exact equivalence between `lp:DP` and the optimal online expected reward (`eqn:optimal`). -/
theorem dpLPVal_eq_optReward : dpLPVal inst = optReward inst := by
  have hleast : IsLeast (dpObj inst '' {V | IsDPFeasible inst V}) (optReward inst) := by
    refine ⟨⟨dpVal inst, isDPFeasible_dpVal inst, ?_⟩, ?_⟩
    · rw [dpObj_def, optReward_def]
    rintro _ ⟨V, hV, rfl⟩
    rw [optReward_def, dpObj_def]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (dpVal_le_of_isDPFeasible inst hV 0 inst.C (inCapRange_init inst) s) ENNReal.toReal_nonneg
  exact hleast.csInf_eq

end ExactDPLP

/-! ### 2. Linear Approximation LP (`lp:ADP`), Slack Matrix LP, and Lemma 1 (`lem:LPupperbound`) -/

section LinearApproxLP

variable {S : Type*} (inst : NRMInstance S)

/-- Linear value-function approximation `V_t(c, s) = θ^t(s) + ∑_i c_i β^t_i(s)` (`eqn:approximate`)
with zero terminal boundary at `t ≥ T`. -/
noncomputable def linApproxVal (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) (t : ℕ) (c : Fin inst.m → ℝ) (s : S) : ℝ :=
  if ht : t < inst.T then
    θ ⟨t, ht⟩ s + ∑ i : Fin inst.m, c i * β ⟨t, ht⟩ i s
  else 0

lemma linApproxVal_of_lt (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ)
    {t : ℕ} (ht : t < inst.T) (c : Fin inst.m → ℝ) (s : S) :
    linApproxVal inst θ β t c s = θ ⟨t, ht⟩ s + ∑ i : Fin inst.m, c i * β ⟨t, ht⟩ i s := by
  simp [linApproxVal, ht]

lemma linApproxVal_of_le (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ)
    {t : ℕ} (ht : inst.T ≤ t) (c : Fin inst.m → ℝ) (s : S) :
    linApproxVal inst θ β t c s = 0 := by
  have hnot : ¬ t < inst.T := not_lt.mpr ht
  simp [linApproxVal, hnot]

/-- Next-period parameter `θ^{t+1}(s')` (vanishing when `t + 1 ≥ T`). -/
noncomputable def nextTheta (θ : Fin inst.T → S → ℝ) (t : Fin inst.T) (s' : S) : ℝ :=
  if ht : t.1 + 1 < inst.T then θ ⟨t.1 + 1, ht⟩ s' else 0

lemma nextTheta_def (θ : Fin inst.T → S → ℝ) (t : Fin inst.T) (s' : S) :
    nextTheta inst θ t s' = if ht : t.1 + 1 < inst.T then θ ⟨t.1 + 1, ht⟩ s' else 0 := by
  rfl

lemma nextTheta_of_lt (θ : Fin inst.T → S → ℝ) {t : Fin inst.T} (ht : t.1 + 1 < inst.T) (s' : S) :
    nextTheta inst θ t s' = θ ⟨t.1 + 1, ht⟩ s' := by
  simp [nextTheta, ht]

lemma nextTheta_of_le (θ : Fin inst.T → S → ℝ) {t : Fin inst.T} (ht : inst.T ≤ t.1 + 1) (s' : S) :
    nextTheta inst θ t s' = 0 := by
  simp [nextTheta, not_lt.mpr ht]

/-- Next-period slope `β^{t+1}_i(s')` (vanishing when `t + 1 ≥ T`). -/
noncomputable def nextBeta (β : Fin inst.T → Fin inst.m → S → ℝ) (t : Fin inst.T)
    (i : Fin inst.m) (s' : S) : ℝ :=
  if ht : t.1 + 1 < inst.T then β ⟨t.1 + 1, ht⟩ i s' else 0

lemma nextBeta_def (β : Fin inst.T → Fin inst.m → S → ℝ) (t : Fin inst.T)
    (i : Fin inst.m) (s' : S) :
    nextBeta inst β t i s' = if ht : t.1 + 1 < inst.T then β ⟨t.1 + 1, ht⟩ i s' else 0 := by
  rfl

lemma nextBeta_of_lt (β : Fin inst.T → Fin inst.m → S → ℝ) {t : Fin inst.T}
    (ht : t.1 + 1 < inst.T) (i : Fin inst.m) (s' : S) :
    nextBeta inst β t i s' = β ⟨t.1 + 1, ht⟩ i s' := by
  simp [nextBeta, ht]

lemma nextBeta_of_le (β : Fin inst.T → Fin inst.m → S → ℝ) {t : Fin inst.T}
    (ht : inst.T ≤ t.1 + 1) (i : Fin inst.m) (s' : S) :
    nextBeta inst β t i s' = 0 := by
  simp [nextBeta, not_lt.mpr ht]

variable [Fintype S]

/-- Feasibility for the approximate DP LP (`lp:ADP`, `const:ADP`). -/
def IsADPFeasible (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) : Prop :=
  (∀ t s, 0 ≤ θ t s) ∧
  (∀ t i s, 0 ≤ β t i s) ∧
  (∀ (t : Fin inst.T) (s : S),
    posPart (inst.r (inst.typeOf s) -
        ∑ s' : S, (inst.trans t s s').toReal *
          ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s') +
      ∑ i : Fin inst.m, inst.C i *
        posPart ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
      θ t s - ∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ t s')

lemma isADPFeasible_def (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) :
    IsADPFeasible inst θ β =
      ((∀ t s, 0 ≤ θ t s) ∧
      (∀ t i s, 0 ≤ β t i s) ∧
      (∀ (t : Fin inst.T) (s : S),
        posPart (inst.r (inst.typeOf s) -
            ∑ s' : S, (inst.trans t s s').toReal *
              ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s') +
          ∑ i : Fin inst.m, inst.C i *
            posPart ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
          θ t s - ∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ t s')) := by
  rfl

/-- Objective function `Ob:ADP` of `lp:ADP`:
`∑_s p_1(s) (θ^1(s) + ∑_i C_i β^1_i(s))` (zero when `T = 0`). -/
noncomputable def adpObj (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) : ℝ :=
  if hT : 0 < inst.T then
    ∑ s : S, (inst.initDist s).toReal *
      (θ ⟨0, hT⟩ s + ∑ i : Fin inst.m, inst.C i * β ⟨0, hT⟩ i s)
  else 0

lemma adpObj_def (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) :
    adpObj inst θ β =
      if hT : 0 < inst.T then
        ∑ s : S, (inst.initDist s).toReal *
          (θ ⟨0, hT⟩ s + ∑ i : Fin inst.m, inst.C i * β ⟨0, hT⟩ i s)
      else 0 := by
  rfl

lemma adpObj_eq_dpObj_linApproxVal (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) :
    adpObj inst θ β = dpObj inst (linApproxVal inst θ β) := by
  rw [adpObj_def, dpObj_def]
  split_ifs with hT
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [linApproxVal_of_lt inst θ β hT]
  · have hle : inst.T ≤ 0 := not_lt.mp hT
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [linApproxVal_of_le inst θ β hle, mul_zero]

lemma adpObj_nonneg {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsADPFeasible inst θ β) : 0 ≤ adpObj inst θ β := by
  rw [adpObj_def]
  split_ifs with hT
  · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    exact add_nonneg (h.1 ⟨0, hT⟩ s) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (inst.hC i) (h.2.1 ⟨0, hT⟩ i s))
  · exact le_rfl

/-- Explicit feasible solution `(θ, β)` showing `lp:ADP` is always feasible. -/
theorem exists_isADPFeasible :
    ∃ (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ),
      IsADPFeasible inst θ β := by
  let R : ℝ := ∑ s : S, posPart (inst.r (inst.typeOf s))
  refine ⟨fun t _ ↦ ((inst.T - t.1 : ℕ) : ℝ) * R, fun _ _ _ ↦ 0, ?_, ?_, ?_⟩
  · intro t _
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun s _ ↦ posPart_nonneg _)
  · intro _ _ _; exact le_rfl
  · intro t s
    have hR_nn : 0 ≤ R := Finset.sum_nonneg fun s' _ ↦ posPart_nonneg _
    have hs_le : posPart (inst.r (inst.typeOf s)) ≤ R :=
      Finset.single_le_sum (f := fun s' : S ↦ posPart (inst.r (inst.typeOf s')))
        (fun s' _ ↦ posPart_nonneg _) (Finset.mem_univ s)
    have hnb : ∀ i s', nextBeta inst (fun _ _ _ ↦ (0 : ℝ)) t i s' = 0 := by
      intro i s'; simp [nextBeta]
    simp only [hnb, mul_zero, Finset.sum_const_zero, sub_zero, posPart_apply, max_self,
      add_zero]
    change posPart (inst.r (inst.typeOf s)) ≤
      ((inst.T - t.1 : ℕ) : ℝ) * R -
        ∑ s' : S, (inst.trans t s s').toReal *
          nextTheta inst (fun u _ ↦ ((inst.T - u.1 : ℕ) : ℝ) * R) t s'
    by_cases hlt : t.1 + 1 < inst.T
    · have hnt : ∀ s', nextTheta inst (fun u _ ↦ ((inst.T - u.1 : ℕ) : ℝ) * R) t s' =
          ((inst.T - (t.1 + 1) : ℕ) : ℝ) * R := fun s' ↦ by
        simp [nextTheta, hlt]
      simp_rw [hnt, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      have hcast : ((inst.T - t.1 : ℕ) : ℝ) = ((inst.T - (t.1 + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : inst.T - t.1 = (inst.T - (t.1 + 1)) + 1)
      rw [hcast]
      linarith
    · have hnt : ∀ s', nextTheta inst (fun u _ ↦ ((inst.T - u.1 : ℕ) : ℝ) * R) t s' = 0 :=
        fun s' ↦ by simp [nextTheta, hlt]
      simp_rw [hnt, mul_zero, Finset.sum_const_zero, sub_zero]
      have hge1 : (1 : ℝ) ≤ ((inst.T - t.1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt t.2)
      calc posPart (inst.r (inst.typeOf s))
          ≤ 1 * R := by linarith
        _ ≤ ((inst.T - t.1 : ℕ) : ℝ) * R := mul_le_mul_of_nonneg_right hge1 hR_nn

/-- Optimal objective value `V̂*` of `lp:ADP`. -/
noncomputable def adpLPVal : ℝ :=
  sInf {v : ℝ | ∃ θ β, IsADPFeasible inst θ β ∧ v = adpObj inst θ β}

lemma adpLPVal_def :
    adpLPVal inst = sInf {v : ℝ | ∃ θ β, IsADPFeasible inst θ β ∧ v = adpObj inst θ β} := by
  rfl

lemma adpLPVal_le_adpObj {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsADPFeasible inst θ β) : adpLPVal inst ≤ adpObj inst θ β := by
  refine csInf_le ⟨0, ?_⟩ ⟨θ, β, h, rfl⟩
  rintro _ ⟨θ', β', h', rfl⟩
  exact adpObj_nonneg inst h'

/-- Decision-variable index type for the standard inequality LP reformulation of `lp:ADP`
(`L320–324`): `θ^t(s)`, `β^t_i(s)`, reward slack `ξ^t(s) ≥ 0`, and slope slacks `η^t_i(s) ≥ 0`. -/
abbrev ADPVar (inst : NRMInstance S) : Type _ :=
  ((Fin inst.T × S) ⊕ (Fin inst.T × Fin inst.m × S)) ⊕
    ((Fin inst.T × S) ⊕ (Fin inst.T × Fin inst.m × S))

/-- Constraint index type for the standard inequality LP reformulation of `lp:ADP`:
main Bellman inequality (`const:ADP`), `ξ^t(s)` lower bound, and `η^t_i(s)` lower bounds. -/
abbrev ADPRow (inst : NRMInstance S) : Type _ :=
  (Fin inst.T × S) ⊕ ((Fin inst.T × S) ⊕ (Fin inst.T × Fin inst.m × S))

/-- Matrix `A` of the standard inequality LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` equivalent to
`lp:ADP` (`L320–324`). -/
noncomputable def adpMatrix : Matrix (ADPRow inst) (ADPVar inst) ℝ := by
  classical
  exact Matrix.of fun row col ↦
    match row with
    | .inl (t, s) =>
      match col with
      | .inl (.inl (t', s')) =>
        (if t' = t ∧ s' = s then (1 : ℝ) else 0) -
          (if t'.1 = t.1 + 1 then (inst.trans t s s').toReal else 0)
      | .inl (.inr _) => 0
      | .inr (.inl (t', s')) => if t' = t ∧ s' = s then (-1 : ℝ) else 0
      | .inr (.inr (t', i', s')) => if t' = t ∧ s' = s then -inst.C i' else 0
    | .inr (.inl (t, s)) =>
      match col with
      | .inl (.inl _) => 0
      | .inl (.inr (t', i', s')) =>
        if t'.1 = t.1 + 1 then
          (inst.trans t s s').toReal * reqVal inst (inst.typeOf s) i'
        else 0
      | .inr (.inl (t', s')) => if t' = t ∧ s' = s then (1 : ℝ) else 0
      | .inr (.inr _) => 0
    | .inr (.inr (t, i, s)) =>
      match col with
      | .inl (.inl _) => 0
      | .inl (.inr (t', i', s')) =>
        (if t' = t ∧ i' = i ∧ s' = s then (1 : ℝ) else 0) -
          (if t'.1 = t.1 + 1 ∧ i' = i then (inst.trans t s s').toReal else 0)
      | .inr (.inl _) => 0
      | .inr (.inr (t', i', s')) =>
        if t' = t ∧ i' = i ∧ s' = s then (1 : ℝ) else 0

/-- Right-hand side vector `b` of the standard inequality LP equivalent to `lp:ADP`. -/
noncomputable def adpRHS : ADPRow inst → ℝ
  | .inl _ => 0
  | .inr (.inl (_, s)) => inst.r (inst.typeOf s)
  | .inr (.inr _) => 0

/-- Objective cost vector `c` of the standard inequality LP equivalent to `lp:ADP` (`Ob:ADP`). -/
noncomputable def adpCost : ADPVar inst → ℝ
  | .inl (.inl (t, s)) => if t.1 = 0 then (inst.initDist s).toReal else 0
  | .inl (.inr (t, i, s)) => if t.1 = 0 then (inst.initDist s).toReal * inst.C i else 0
  | .inr _ => 0

omit [Fintype S] in
private lemma sum_fin_succ_eq_next {f : Fin inst.T → ℝ} (t : Fin inst.T) :
    (∑ t' : Fin inst.T, if t'.1 = t.1 + 1 then f t' else 0) =
      if ht : t.1 + 1 < inst.T then f ⟨t.1 + 1, ht⟩ else 0 := by
  split_ifs with ht
  · refine (Finset.sum_eq_single ⟨t.1 + 1, ht⟩ ?_ ?_).trans ?_
    · intro t' _ hne
      exact ite_eq_right_iff.mpr fun hval ↦ False.elim (hne (Fin.ext hval))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn rfl)
  · refine Finset.sum_eq_zero fun t' _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hval ↦ False.elim (ht (hval ▸ t'.2))

private lemma adpMatrix_mulVec_inl (x : ADPVar inst → ℝ) (t : Fin inst.T) (s : S) :
    (adpMatrix inst *ᵥ x) (.inl (t, s)) =
      x (.inl (.inl (t, s))) -
        (∑ s' : S, (inst.trans t s s').toReal *
          nextTheta inst (fun u s'' ↦ x (.inl (.inl (u, s'')))) t s') -
        x (.inr (.inl (t, s))) -
        ∑ i : Fin inst.m, inst.C i * x (.inr (.inr (t, i, s))) := by
  classical
  simp only [adpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero, sub_mul]
  have h1 :
      (∑ t' : Fin inst.T, ∑ s' : S,
        ((if t' = t ∧ s' = s then (1 : ℝ) else 0) * x (.inl (.inl (t', s'))) -
          (if t'.1 = t.1 + 1 then (inst.trans t s s').toReal else 0) *
            x (.inl (.inl (t', s'))))) =
      x (.inl (.inl (t, s))) -
        ∑ s' : S, (inst.trans t s s').toReal *
          nextTheta inst (fun u s'' ↦ x (.inl (.inl (u, s'')))) t s' := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    · simp [ite_and]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      have hnx := sum_fin_succ_eq_next inst
        (f := fun t' ↦ (inst.trans t s s').toReal * x (.inl (.inl (t', s')))) t
      have hmul : ∀ t' : Fin inst.T,
          (if t'.1 = t.1 + 1 then (inst.trans t s s').toReal else 0) *
            x (.inl (.inl (t', s'))) =
          if t'.1 = t.1 + 1 then
            (inst.trans t s s').toReal * x (.inl (.inl (t', s')))
          else 0 := fun t' ↦ by split_ifs <;> ring
      simp_rw [hmul]
      rw [hnx, nextTheta]
      split_ifs <;> ring
  have h2 :
      (∑ t' : Fin inst.T, ∑ s' : S,
        (if t' = t ∧ s' = s then (-1 : ℝ) else 0) * x (.inr (.inl (t', s')))) =
      -x (.inr (.inl (t, s))) := by
    simp [ite_and]
  have h3 :
      (∑ t' : Fin inst.T, ∑ i' : Fin inst.m, ∑ s' : S,
        (if t' = t ∧ s' = s then -inst.C i' else 0) * x (.inr (.inr (t', i', s')))) =
      -∑ i : Fin inst.m, inst.C i * x (.inr (.inr (t, i, s))) := by
    have hts : ∀ t' i' s',
        (if t' = t ∧ s' = s then -inst.C i' else 0) * x (.inr (.inr (t', i', s'))) =
        if t' = t then if s' = s then -(inst.C i' * x (.inr (.inr (t', i', s')))) else 0
        else 0 := by
      intro t' i' s'
      by_cases ht' : t' = t <;> by_cases hs' : s' = s <;> simp [ht', hs']
    simp_rw [hts]
    simp [Finset.sum_neg_distrib]
  rw [h1, h2, h3]
  ring

private lemma adpMatrix_mulVec_inr_inl (x : ADPVar inst → ℝ) (t : Fin inst.T) (s : S) :
    (adpMatrix inst *ᵥ x) (.inr (.inl (t, s))) =
      (∑ s' : S, (inst.trans t s s').toReal *
        ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i *
          nextBeta inst (fun u i' s'' ↦ x (.inl (.inr (u, i', s'')))) t i s') +
      x (.inr (.inl (t, s))) := by
  classical
  simp only [adpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  congr 1
  · trans (∑ i' : Fin inst.m, ∑ s' : S, ∑ t' : Fin inst.T,
      (if t'.1 = t.1 + 1 then
        (inst.trans t s s').toReal * reqVal inst (inst.typeOf s) i'
      else 0) * x (.inl (.inr (t', i', s'))))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hnx := sum_fin_succ_eq_next inst
        (f := fun t' ↦ (inst.trans t s s').toReal * reqVal inst (inst.typeOf s) i' *
          x (.inl (.inr (t', i', s')))) t
      have hmul : ∀ t' : Fin inst.T,
          (if t'.1 = t.1 + 1 then
            (inst.trans t s s').toReal * reqVal inst (inst.typeOf s) i'
          else 0) * x (.inl (.inr (t', i', s'))) =
          if t'.1 = t.1 + 1 then
            (inst.trans t s s').toReal * reqVal inst (inst.typeOf s) i' *
              x (.inl (.inr (t', i', s')))
          else 0 := fun t' ↦ by split_ifs <;> ring
      simp_rw [hmul]
      rw [hnx, nextBeta]
      split_ifs <;> ring
  · simp [ite_and]

private lemma adpMatrix_mulVec_inr_inr (x : ADPVar inst → ℝ) (t : Fin inst.T)
    (i : Fin inst.m) (s : S) :
    (adpMatrix inst *ᵥ x) (.inr (.inr (t, i, s))) =
      x (.inl (.inr (t, i, s))) -
        (∑ s' : S, (inst.trans t s s').toReal *
          nextBeta inst (fun u i' s'' ↦ x (.inl (.inr (u, i', s'')))) t i s') +
        x (.inr (.inr (t, i, s))) := by
  classical
  simp only [adpMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  · simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · have h1 : ∀ t' i' s',
          (if t' = t ∧ i' = i ∧ s' = s then (1 : ℝ) else 0) * x (.inl (.inr (t', i', s'))) =
          if t' = t then if i' = i then if s' = s then x (.inl (.inr (t', i', s')))
            else 0 else 0 else 0 := by
        intro t' i' s'
        by_cases ht' : t' = t <;> by_cases hi' : i' = i <;> by_cases hs' : s' = s <;>
          simp [ht', hi', hs']
      simp_rw [h1]; simp
    · trans (∑ i' : Fin inst.m, ∑ s' : S, ∑ t' : Fin inst.T,
        (if t'.1 = t.1 + 1 ∧ i' = i then (inst.trans t s s').toReal else 0) *
          x (.inl (.inr (t', i', s'))))
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_comm
      · have hi : ∀ i' : Fin inst.m,
            (∑ s' : S, ∑ t' : Fin inst.T,
              (if t'.1 = t.1 + 1 ∧ i' = i then (inst.trans t s s').toReal else 0) *
                x (.inl (.inr (t', i', s')))) =
            if i' = i then
              ∑ s' : S, (inst.trans t s s').toReal *
                nextBeta inst (fun u j s'' ↦ x (.inl (.inr (u, j, s'')))) t i s'
            else 0 := by
          intro i'
          by_cases hii : i' = i
          · subst hii
            simp only [and_true, ↓reduceIte]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            have hnx := sum_fin_succ_eq_next inst
              (f := fun t' ↦ (inst.trans t s s').toReal * x (.inl (.inr (t', i', s')))) t
            have hmul : ∀ t' : Fin inst.T,
                (if t'.1 = t.1 + 1 then (inst.trans t s s').toReal else 0) *
                  x (.inl (.inr (t', i', s'))) =
                if t'.1 = t.1 + 1 then
                  (inst.trans t s s').toReal * x (.inl (.inr (t', i', s')))
                else 0 := fun t' ↦ by split_ifs <;> ring
            simp_rw [hmul]
            rw [hnx, nextBeta]
            split_ifs <;> ring
          · simp [hii]
        simp_rw [hi]; simp
  · have h2 : ∀ t' i' s',
        (if t' = t ∧ i' = i ∧ s' = s then (1 : ℝ) else 0) * x (.inr (.inr (t', i', s'))) =
        if t' = t then if i' = i then if s' = s then x (.inr (.inr (t', i', s')))
          else 0 else 0 else 0 := by
      intro t' i' s'
      by_cases ht' : t' = t <;> by_cases hi' : i' = i <;> by_cases hs' : s' = s <;>
        simp [ht', hi', hs']
    simp_rw [h2]; simp

private lemma adpCost_dotProduct (x : ADPVar inst → ℝ) :
    adpCost inst ⬝ᵥ x =
      adpObj inst (fun t s ↦ x (.inl (.inl (t, s))))
        (fun t i s ↦ x (.inl (.inr (t, i, s)))) := by
  classical
  simp only [adpCost, adpObj_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    zero_mul, Finset.sum_const_zero, add_zero]
  split_ifs with hT
  · have hθ :
        (∑ t : Fin inst.T, ∑ s : S,
          (if t.1 = 0 then (inst.initDist s).toReal else 0) * x (.inl (.inl (t, s)))) =
        ∑ s : S, (inst.initDist s).toReal * x (.inl (.inl (⟨0, hT⟩, s))) := by
      refine (Finset.sum_eq_single ⟨0, hT⟩ ?_ ?_).trans ?_
      · intro t _ hne
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have ht0 : t.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp [ht0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp
    have hβ :
        (∑ t : Fin inst.T, ∑ i : Fin inst.m, ∑ s : S,
          (if t.1 = 0 then (inst.initDist s).toReal * inst.C i else 0) *
            x (.inl (.inr (t, i, s)))) =
        ∑ s : S, (inst.initDist s).toReal *
          ∑ i : Fin inst.m, inst.C i * x (.inl (.inr (⟨0, hT⟩, i, s))) := by
      refine (Finset.sum_eq_single ⟨0, hT⟩ ?_ ?_).trans ?_
      · intro t _ hne
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        have ht0 : t.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp [ht0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · simp only [↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hθ, hβ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  · have h0 : ∀ t : Fin inst.T, False := fun t ↦ hT (Nat.zero_le t.1 |>.trans_lt t.2)
    have hz1 : (∑ t : Fin inst.T, ∑ s : S,
        (if t.1 = 0 then (inst.initDist s).toReal else 0) * x (.inl (.inl (t, s)))) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ (h0 t).elim
    have hz2 : (∑ t : Fin inst.T, ∑ i : Fin inst.m, ∑ s : S,
        (if t.1 = 0 then (inst.initDist s).toReal * inst.C i else 0) *
          x (.inl (.inr (t, i, s)))) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ (h0 t).elim
    rw [hz1, hz2, add_zero]

private noncomputable def packADPVar (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) : ADPVar inst → ℝ
  | .inl (.inl (t, s)) => θ t s
  | .inl (.inr (t, i, s)) => β t i s
  | .inr (.inl (t, s)) =>
    posPart (inst.r (inst.typeOf s) -
      ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s')
  | .inr (.inr (t, i, s)) =>
    posPart ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s)

private lemma isIneqPrimalFeasible_packADPVar {θ : Fin inst.T → S → ℝ}
    {β : Fin inst.T → Fin inst.m → S → ℝ} (h : IsADPFeasible inst θ β) :
    IsIneqPrimalFeasible (adpMatrix inst) (adpRHS inst) (packADPVar inst θ β) := by
  rw [isIneqPrimalFeasible_iff]
  refine ⟨fun row ↦ ?_, fun col ↦ ?_⟩
  · rcases row with ⟨t, s⟩ | (⟨t, s⟩ | ⟨t, i, s⟩)
    · rw [adpMatrix_mulVec_inl, adpRHS]
      have hc := h.2.2 t s
      dsimp [packADPVar] at hc ⊢
      linarith
    · rw [adpMatrix_mulVec_inr_inl, adpRHS]
      dsimp [packADPVar]
      have hp := le_posPart (inst.r (inst.typeOf s) -
        ∑ s' : S, (inst.trans t s s').toReal *
          ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s')
      linarith
    · rw [adpMatrix_mulVec_inr_inr, adpRHS]
      dsimp [packADPVar]
      have hp := le_posPart
        ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s)
      linarith
  · rcases col with (⟨t, s⟩ | ⟨t, i, s⟩) | (⟨t, s⟩ | ⟨t, i, s⟩)
    · exact h.1 t s
    · exact h.2.1 t i s
    · exact posPart_nonneg _
    · exact posPart_nonneg _

private lemma isADPFeasible_of_isIneqPrimalFeasible {x : ADPVar inst → ℝ}
    (hx : IsIneqPrimalFeasible (adpMatrix inst) (adpRHS inst) x) :
    IsADPFeasible inst (fun t s ↦ x (.inl (.inl (t, s))))
      (fun t i s ↦ x (.inl (.inr (t, i, s)))) := by
  refine ⟨fun t s ↦ hx.nonneg (.inl (.inl (t, s))),
    fun t i s ↦ hx.nonneg (.inl (.inr (t, i, s))), fun t s ↦ ?_⟩
  have hmain := hx.le_mulVec (.inl (t, s))
  rw [adpMatrix_mulVec_inl, adpRHS] at hmain
  have hξ := hx.le_mulVec (.inr (.inl (t, s)))
  rw [adpMatrix_mulVec_inr_inl, adpRHS] at hξ
  have hξ_nn := hx.nonneg (.inr (.inl (t, s)))
  have hpos_ξ :
      posPart (inst.r (inst.typeOf s) -
        ∑ s' : S, (inst.trans t s s').toReal *
          ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i *
            nextBeta inst (fun u i' s'' ↦ x (.inl (.inr (u, i', s'')))) t i s') ≤
      x (.inr (.inl (t, s))) :=
    posPart_le_iff.mpr ⟨by linarith, hξ_nn⟩
  have hpos_η :
      ∑ i : Fin inst.m, inst.C i *
        posPart ((∑ s' : S, (inst.trans t s s').toReal *
          nextBeta inst (fun u i' s'' ↦ x (.inl (.inr (u, i', s'')))) t i s') -
          x (.inl (.inr (t, i, s)))) ≤
      ∑ i : Fin inst.m, inst.C i * x (.inr (.inr (t, i, s))) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (inst.hC i)
    have hη := hx.le_mulVec (.inr (.inr (t, i, s)))
    rw [adpMatrix_mulVec_inr_inr, adpRHS] at hη
    exact posPart_le_iff.mpr ⟨by linarith, hx.nonneg (.inr (.inr (t, i, s)))⟩
  linarith

/-- Exact equivalence (`L320–324`): the optimal objective value `adpLPVal inst` of `lp:ADP`
coincides with the standard inequality-form LP infimum over
`LinearProgramming.IsIneqPrimalFeasible`. -/
theorem adpLPVal_eq_sInf_ineqPrimal :
    adpLPVal inst =
      sInf ((adpCost inst ⬝ᵥ ·) ''
        {x : ADPVar inst → ℝ | IsIneqPrimalFeasible (adpMatrix inst) (adpRHS inst) x}) := by
  have himg :
      {v : ℝ | ∃ θ β, IsADPFeasible inst θ β ∧ v = adpObj inst θ β} =
      (adpCost inst ⬝ᵥ ·) ''
        {x : ADPVar inst → ℝ | IsIneqPrimalFeasible (adpMatrix inst) (adpRHS inst) x} := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨θ, β, h, rfl⟩
      refine ⟨packADPVar inst θ β, isIneqPrimalFeasible_packADPVar inst h, ?_⟩
      dsimp only []
      rw [adpCost_dotProduct]
      rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, _, isADPFeasible_of_isIneqPrimalFeasible inst hx, ?_⟩
      dsimp only []
      exact adpCost_dotProduct inst x
  rw [adpLPVal_def, himg]

/-- Existence of an optimal solution `(θ*, β*)` attaining `adpLPVal inst` in `lp:ADP`. -/
theorem exists_isADPFeasible_adpObj_eq_adpLPVal :
    ∃ (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ),
      IsADPFeasible inst θ β ∧ adpObj inst θ β = adpLPVal inst := by
  obtain ⟨θ₀, β₀, h₀⟩ := exists_isADPFeasible inst
  have hfeas : ∃ x, IsIneqPrimalFeasible (adpMatrix inst) (adpRHS inst) x :=
    ⟨packADPVar inst θ₀ β₀, isIneqPrimalFeasible_packADPVar inst h₀⟩
  have hbdd :
      BddBelow ((adpCost inst ⬝ᵥ ·) ''
        {x | IsIneqPrimalFeasible (adpMatrix inst) (adpRHS inst) x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change 0 ≤ adpCost inst ⬝ᵥ x
    rw [adpCost_dotProduct]
    exact adpObj_nonneg inst (isADPFeasible_of_isIneqPrimalFeasible inst hx)
  obtain ⟨x, _, hxOpt, -, _⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hfeas hbdd
  refine ⟨fun t s ↦ x (.inl (.inl (t, s))), fun t i s ↦ x (.inl (.inr (t, i, s))),
    isADPFeasible_of_isIneqPrimalFeasible inst hxOpt.isIneqPrimalFeasible, ?_⟩
  rw [← adpCost_dotProduct, hxOpt.dotProduct_eq_sInf, ← adpLPVal_eq_sInf_ineqPrimal]

/-- Intermediate linear-relaxation constraints (`eqn:042510`–`eqn:042512` in Appendix B) obtained
by substituting `linApproxVal` into `lp:DP` over `0 ≤ c ≤ C`: both the skip branch (`eqn:042511`)
and the serve branch (`eqn:042510`) hold. -/
def IsLinRelaxFeasible (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) : Prop :=
  (∀ t s, 0 ≤ θ t s) ∧
  (∀ t i s, 0 ≤ β t i s) ∧
  (∀ (t : Fin inst.T) (s : S) (c : Fin inst.m → ℝ), InCapRange inst c →
    (∑ i : Fin inst.m, c i *
        ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
      θ t s - ∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ t s') ∧
    (canServe inst c (inst.typeOf s) →
      (inst.r (inst.typeOf s) -
          ∑ s' : S, (inst.trans t s s').toReal *
            ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s') +
        ∑ i : Fin inst.m, c i *
          ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
        θ t s - ∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ t s'))

lemma isLinRelaxFeasible_def (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) :
    IsLinRelaxFeasible inst θ β =
      ((∀ t s, 0 ≤ θ t s) ∧
      (∀ t i s, 0 ≤ β t i s) ∧
      (∀ (t : Fin inst.T) (s : S) (c : Fin inst.m → ℝ), InCapRange inst c →
        (∑ i : Fin inst.m, c i *
            ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
          θ t s - ∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ t s') ∧
        (canServe inst c (inst.typeOf s) →
          (inst.r (inst.typeOf s) -
              ∑ s' : S, (inst.trans t s s').toReal *
                ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s') +
            ∑ i : Fin inst.m, c i *
              ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
            θ t s - ∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ t s'))) := by
  rfl

/-- Every feasible solution of `lp:ADP` satisfies the linear-relaxation constraints
(`eqn:042510`–`eqn:042512` on `0 ≤ c ≤ C`, `L761–768`). -/
lemma isLinRelaxFeasible_of_isADPFeasible {θ : Fin inst.T → S → ℝ}
    {β : Fin inst.T → Fin inst.m → S → ℝ} (h : IsADPFeasible inst θ β) :
    IsLinRelaxFeasible inst θ β := by
  refine ⟨h.1, h.2.1, fun t s c hc ↦ ?_⟩
  have h2 :
      ∑ i : Fin inst.m, c i *
        ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) ≤
      ∑ i : Fin inst.m, inst.C i *
        posPart ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set δ := (∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β t i s') - β t i s
    calc
      c i * δ ≤ c i * posPart δ := mul_le_mul_of_nonneg_left (le_posPart δ) (hc i).1
      _ ≤ inst.C i * posPart δ := mul_le_mul_of_nonneg_right (hc i).2 (posPart_nonneg δ)
  have hadp := h.2.2 t s
  have hpos0 := posPart_nonneg (inst.r (inst.typeOf s) -
    ∑ s' : S, (inst.trans t s s').toReal *
      ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s')
  have hpos1 := le_posPart (inst.r (inst.typeOf s) -
    ∑ s' : S, (inst.trans t s s').toReal *
      ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β t i s')
  exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- Substitution lemma (`eqn:042510`–`eqn:042512`): if `(θ, β)` satisfies `IsLinRelaxFeasible`,
then `linApproxVal inst θ β` is feasible for `lp:DP`. -/
lemma isDPFeasible_linApproxVal_of_isLinRelaxFeasible {θ : Fin inst.T → S → ℝ}
    {β : Fin inst.T → Fin inst.m → S → ℝ} (h : IsLinRelaxFeasible inst θ β) :
    IsDPFeasible inst (linApproxVal inst θ β) := by
  refine ⟨fun t ht c s ↦ linApproxVal_of_le inst θ β ht c s, fun t ht c hc s ↦ ?_⟩
  let tf : Fin inst.T := ⟨t, ht⟩
  have hnext_eq : ∀ (c' : Fin inst.m → ℝ) (s' : S),
      linApproxVal inst θ β (t + 1) c' s' =
        nextTheta inst θ tf s' + ∑ i : Fin inst.m, c' i * nextBeta inst β tf i s' := by
    intro c' s'
    by_cases hlt : t + 1 < inst.T
    · rw [linApproxVal_of_lt inst θ β hlt]
      simp [nextTheta, nextBeta, tf, hlt]
    · rw [linApproxVal_of_le inst θ β (not_lt.mp hlt)]
      simp [nextTheta, nextBeta, tf, hlt]
  have hnn : 0 ≤ linApproxVal inst θ β t c s := by
    rw [linApproxVal_of_lt inst θ β ht]
    exact add_nonneg (h.1 tf s) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i).1 (h.2.1 tf i s))
  obtain ⟨hskip, hserve⟩ := h.2.2 tf s c hc
  have hsum_skip :
      (∑ s' : S, (inst.trans t s s').toReal * linApproxVal inst θ β (t + 1) c s') =
      (∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ tf s') +
        ∑ i : Fin inst.m, c i *
          ∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β tf i s' := by
    simp_rw [hnext_eq, mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun s' _ ↦ by ring
  have hcur : linApproxVal inst θ β t c s =
      θ tf s + ∑ i : Fin inst.m, c i * β tf i s := linApproxVal_of_lt inst θ β ht c s
  have hdiff :
      (∑ i : Fin inst.m, c i *
        ((∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β tf i s') - β tf i s)) =
      (∑ i : Fin inst.m, c i *
        ∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β tf i s') -
        ∑ i : Fin inst.m, c i * β tf i s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨hnn, ?_, fun hcs ↦ ?_⟩
  · rw [hsum_skip, hcur]
    change (∑ s' : S, (inst.trans tf.1 s s').toReal * nextTheta inst θ tf s') +
        (∑ i : Fin inst.m, c i *
          ∑ s' : S, (inst.trans tf.1 s s').toReal * nextBeta inst β tf i s') ≤
      θ tf s + ∑ i : Fin inst.m, c i * β tf i s
    linarith [hskip, hdiff]
  · have hsum_serve :
        (∑ s' : S, (inst.trans t s s').toReal *
          linApproxVal inst θ β (t + 1) (consumeCap inst c (inst.typeOf s)) s') =
        (∑ s' : S, (inst.trans t s s').toReal * nextTheta inst θ tf s') +
          (∑ i : Fin inst.m, c i *
            ∑ s' : S, (inst.trans t s s').toReal * nextBeta inst β tf i s') -
          ∑ s' : S, (inst.trans t s s').toReal *
            ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β tf i s' := by
      simp_rw [hnext_eq, consumeCap_apply, sub_mul, Finset.sum_sub_distrib]
      have hexp : ∀ s' : S,
          (inst.trans t s s').toReal *
            (nextTheta inst θ tf s' +
              ((∑ x : Fin inst.m, c x * nextBeta inst β tf x s') -
                ∑ x : Fin inst.m, reqVal inst (inst.typeOf s) x * nextBeta inst β tf x s')) =
          (inst.trans t s s').toReal * nextTheta inst θ tf s' +
            (inst.trans t s s').toReal * (∑ x : Fin inst.m, c x * nextBeta inst β tf x s') -
            (inst.trans t s s').toReal *
              ∑ x : Fin inst.m, reqVal inst (inst.typeOf s) x * nextBeta inst β tf x s' :=
        fun s' ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsum_serve, hcur]
    have hs := hserve hcs
    change inst.r (inst.typeOf s) +
        ((∑ s' : S, (inst.trans tf.1 s s').toReal * nextTheta inst θ tf s') +
          (∑ i : Fin inst.m, c i *
            ∑ s' : S, (inst.trans tf.1 s s').toReal * nextBeta inst β tf i s') -
          ∑ s' : S, (inst.trans tf.1 s s').toReal *
            ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i * nextBeta inst β tf i s') ≤
      θ tf s + ∑ i : Fin inst.m, c i * β tf i s
    linarith [hs, hdiff]

/-- Pointwise DP upper bound: for any feasible `(θ, β)` of `lp:ADP` and any valid capacity vector
`0 ≤ c ≤ C`, `dpVal inst t c s ≤ linApproxVal inst θ β t c s`. -/
theorem dpVal_le_linApproxVal {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsADPFeasible inst θ β) (t : ℕ) {c : Fin inst.m → ℝ} (hc : InCapRange inst c) (s : S) :
    dpVal inst t c s ≤ linApproxVal inst θ β t c s :=
  dpVal_le_of_isDPFeasible inst
    (isDPFeasible_linApproxVal_of_isLinRelaxFeasible inst
      (isLinRelaxFeasible_of_isADPFeasible inst h)) t c hc s

/-- Every feasible solution `(θ, β)` of `lp:ADP` upper-bounds `optReward inst`. -/
theorem optReward_le_adpObj {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsADPFeasible inst θ β) :
    optReward inst ≤ adpObj inst θ β := by
  rw [adpObj_eq_dpObj_linApproxVal, ← dpLPVal_eq_optReward]
  exact csInf_le ⟨0, by
    rintro _ ⟨V, hV, rfl⟩
    exact Finset.sum_nonneg fun s _ ↦
      mul_nonneg ENNReal.toReal_nonneg
        ((dpVal_nonneg inst 0 inst.C s).trans
          (dpVal_le_of_isDPFeasible inst hV 0 inst.C (inCapRange_init inst) s))⟩
    ⟨linApproxVal inst θ β,
      isDPFeasible_linApproxVal_of_isLinRelaxFeasible inst
        (isLinRelaxFeasible_of_isADPFeasible inst h), rfl⟩

/-- **Lemma 1 (`lem:LPupperbound`)**: the optimal objective value `V̂* = adpLPVal inst` of `lp:ADP`
upper-bounds the expected total reward `𝔼[V^{π*}(I)] = optReward inst` of the optimal online
policy. -/
theorem optReward_le_adpLPVal : optReward inst ≤ adpLPVal inst := by
  obtain ⟨θ₀, β₀, h₀⟩ := exists_isADPFeasible inst
  refine le_csInf ⟨adpObj inst θ₀ β₀, θ₀, β₀, h₀, rfl⟩ ?_
  rintro _ ⟨θ, β, h, rfl⟩
  exact optReward_le_adpObj inst h

/-- Corollary of Lemma 1 (`lem:LPupperbound`): every causal randomized online policy collects
expected reward at most `adpLPVal inst`. -/
theorem expectedReward_le_adpLPVal (π : RandOnlinePolicy inst) :
    expectedReward inst π ≤ adpLPVal inst :=
  (expectedReward_le_optReward inst π).trans (optReward_le_adpLPVal inst)

end LinearApproxLP

/-! ### 3. Approximate DP Heuristics (`alg:linearADP` and Basis-Function Extension) -/

section LinearADPHeuristics

variable {S : Type*} [Fintype S] (inst : NRMInstance S)

/-- Approximate DP heuristic policy (`alg:linearADP`, `eqn:100501`, `eqn:100504`): given linear-ADP
slope parameters `β`, serve customer `t` in state `s_t` iff `c_t ≥ a_{j(s_t)}` and
`r_{j(s_t)} ≥ ∑_{s'} p_t(s_t, s') ∑_i a_{i, j(s_t)} β^{t+1}_i(s')`. -/
noncomputable def linearADPPolicy (β : Fin inst.T → Fin inst.m → S → ℝ) :
    RandOnlinePolicy inst where
  prob t h d := by
    classical
    exact if ht : t < inst.T then
      let c := remCap inst (fun u ↦ h u.castSucc) d
      let s := h (Fin.last t)
      let j := inst.typeOf s
      let tf : Fin inst.T := ⟨t, ht⟩
      let oppCost := ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i : Fin inst.m, reqVal inst j i * nextBeta inst β tf i s'
      @ite ℝ (canServe inst c j ∧ oppCost ≤ inst.r j) (Classical.propDecidable _) 1 0
    else 0
  prob_nonneg t h d := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_le_one t h d := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_eq_zero_of_not_canServe t _ h d hcs := by
    classical
    dsimp only []
    by_cases ht : t < inst.T
    · simp only [ht, ↓reduceDIte]
      exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun hc ↦ False.elim (hcs hc.1)
    · simp [ht]

lemma linearADPPolicy_prob_of_lt (β : Fin inst.T → Fin inst.m → S → ℝ)
    {t : ℕ} (ht : t < inst.T) (h : Fin (t + 1) → S) (d : Fin t → Bool) :
    (linearADPPolicy inst β).prob t h d =
      @ite ℝ (canServe inst (remCap inst (fun u ↦ h u.castSucc) d) (inst.typeOf (h (Fin.last t))) ∧
        (∑ s' : S, (inst.trans t (h (Fin.last t)) s').toReal *
          ∑ i : Fin inst.m, reqVal inst (inst.typeOf (h (Fin.last t))) i *
            nextBeta inst β ⟨t, ht⟩ i s') ≤ inst.r (inst.typeOf (h (Fin.last t))))
        (Classical.propDecidable _) 1 0 := by
  classical
  change (if ht' : t < inst.T then _ else 0) = _
  simp [ht]

/-- General basis-function value approximation `V_t(c, s) = θ^t(s) + ∑_{k=1}^K φ_k(c) β^t_k(s)`
(`eqn:100502`). -/
noncomputable def basisApproxVal {K : ℕ} (φ : Fin K → (Fin inst.m → ℝ) → ℝ)
    (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin K → S → ℝ)
    (t : ℕ) (c : Fin inst.m → ℝ) (s : S) : ℝ :=
  if ht : t < inst.T then
    θ ⟨t, ht⟩ s + ∑ k : Fin K, φ k c * β ⟨t, ht⟩ k s
  else 0

omit [Fintype S] in
lemma basisApproxVal_of_lt {K : ℕ} (φ : Fin K → (Fin inst.m → ℝ) → ℝ)
    (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin K → S → ℝ)
    {t : ℕ} (ht : t < inst.T) (c : Fin inst.m → ℝ) (s : S) :
    basisApproxVal inst φ θ β t c s = θ ⟨t, ht⟩ s + ∑ k : Fin K, φ k c * β ⟨t, ht⟩ k s := by
  simp [basisApproxVal, ht]

omit [Fintype S] in
lemma basisApproxVal_of_le {K : ℕ} (φ : Fin K → (Fin inst.m → ℝ) → ℝ)
    (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin K → S → ℝ)
    {t : ℕ} (ht : inst.T ≤ t) (c : Fin inst.m → ℝ) (s : S) :
    basisApproxVal inst φ θ β t c s = 0 := by
  simp [basisApproxVal, not_lt.mpr ht]

/-- Next-period basis weight `β^{t+1}_k(s')` (vanishing when `t + 1 ≥ T`). -/
noncomputable def nextBasisBeta {K : ℕ} (β : Fin inst.T → Fin K → S → ℝ)
    (t : Fin inst.T) (k : Fin K) (s' : S) : ℝ :=
  if ht : t.1 + 1 < inst.T then β ⟨t.1 + 1, ht⟩ k s' else 0

omit [Fintype S] in
lemma nextBasisBeta_def {K : ℕ} (β : Fin inst.T → Fin K → S → ℝ)
    (t : Fin inst.T) (k : Fin K) (s' : S) :
    nextBasisBeta inst β t k s' = if ht : t.1 + 1 < inst.T then β ⟨t.1 + 1, ht⟩ k s' else 0 := by
  rfl

omit [Fintype S] in
lemma nextBasisBeta_of_lt {K : ℕ} (β : Fin inst.T → Fin K → S → ℝ)
    {t : Fin inst.T} (ht : t.1 + 1 < inst.T) (k : Fin K) (s' : S) :
    nextBasisBeta inst β t k s' = β ⟨t.1 + 1, ht⟩ k s' := by
  simp [nextBasisBeta, ht]

omit [Fintype S] in
lemma nextBasisBeta_of_le {K : ℕ} (β : Fin inst.T → Fin K → S → ℝ)
    {t : Fin inst.T} (ht : inst.T ≤ t.1 + 1) (k : Fin K) (s' : S) :
    nextBasisBeta inst β t k s' = 0 := by
  simp [nextBasisBeta, not_lt.mpr ht]

/-- General basis-function approximate DP policy (`eqn:100503`, with next-period weights
`nextBasisBeta` matching `eqn:042601` and `eqn:100501`): serve customer `t` iff `c_t ≥ a_{j(s_t)}`
and `r_{j(s_t)} ≥ ∑_{s'} p_t(s_t, s') ∑_k β^{t+1}_k(s') (φ_k(c_t) - φ_k(c_t - a_{j(s_t)}))`. -/
noncomputable def basisADPPolicy {K : ℕ} (φ : Fin K → (Fin inst.m → ℝ) → ℝ)
    (β : Fin inst.T → Fin K → S → ℝ) : RandOnlinePolicy inst where
  prob t h d := by
    classical
    exact if ht : t < inst.T then
      let c := remCap inst (fun u ↦ h u.castSucc) d
      let s := h (Fin.last t)
      let j := inst.typeOf s
      let tf : Fin inst.T := ⟨t, ht⟩
      let oppCost := ∑ s' : S, (inst.trans t s s').toReal *
        ∑ k : Fin K, nextBasisBeta inst β tf k s' * (φ k c - φ k (consumeCap inst c j))
      @ite ℝ (canServe inst c j ∧ oppCost ≤ inst.r j) (Classical.propDecidable _) 1 0
    else 0
  prob_nonneg t h d := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_le_one t h d := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_eq_zero_of_not_canServe t _ h d hcs := by
    classical
    dsimp only []
    by_cases ht : t < inst.T
    · simp only [ht, ↓reduceDIte]
      exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun hc ↦ False.elim (hcs hc.1)
    · simp [ht]

lemma basisADPPolicy_prob_of_lt {K : ℕ} (φ : Fin K → (Fin inst.m → ℝ) → ℝ)
    (β : Fin inst.T → Fin K → S → ℝ)
    {t : ℕ} (ht : t < inst.T) (h : Fin (t + 1) → S) (d : Fin t → Bool) :
    (basisADPPolicy inst φ β).prob t h d =
      @ite ℝ (canServe inst (remCap inst (fun u ↦ h u.castSucc) d) (inst.typeOf (h (Fin.last t))) ∧
        (∑ s' : S, (inst.trans t (h (Fin.last t)) s').toReal *
          ∑ k : Fin K, nextBasisBeta inst β ⟨t, ht⟩ k s' *
            (φ k (remCap inst (fun u ↦ h u.castSucc) d) -
              φ k (consumeCap inst (remCap inst (fun u ↦ h u.castSucc) d)
                (inst.typeOf (h (Fin.last t)))))) ≤ inst.r (inst.typeOf (h (Fin.last t))))
        (Classical.propDecidable _) 1 0 := by
  classical
  change (if ht' : t < inst.T then _ else 0) = _
  simp [ht]

/-- Coordinate specialization (`L598`): when `K = m` and `φ_i(c) = c_i`, `basisADPPolicy` recovers
`linearADPPolicy` identically. -/
theorem basisADPPolicy_coord_eq_linearADPPolicy (β : Fin inst.T → Fin inst.m → S → ℝ) :
    basisADPPolicy inst (fun (i : Fin inst.m) (c : Fin inst.m → ℝ) ↦ c i) β =
      linearADPPolicy inst β := by
  classical
  cases h1 : basisADPPolicy inst (fun (i : Fin inst.m) (c : Fin inst.m → ℝ) ↦ c i) β with
  | mk prob1 nn1 le1 z1 =>
    cases h2 : linearADPPolicy inst β with
    | mk prob2 nn2 le2 z2 =>
      have hp : prob1 = prob2 := by
        funext t h d
        have hp1 : prob1 t h d =
            (basisADPPolicy inst (fun i c ↦ c i) β).prob t h d := by rw [h1]
        have hp2 : prob2 t h d = (linearADPPolicy inst β).prob t h d := by rw [h2]
        rw [hp1, hp2]
        dsimp [basisADPPolicy, linearADPPolicy]
        split_ifs with ht hc1 hc2 hc2'
        · rfl
        · exfalso
          apply hc2
          refine ⟨hc1.1, ?_⟩
          have hopp :
              (∑ s' : S, (inst.trans t (h (Fin.last t)) s').toReal *
                ∑ i : Fin inst.m, reqVal inst (inst.typeOf (h (Fin.last t))) i *
                  nextBeta inst β ⟨t, ht⟩ i s') =
              ∑ s' : S, (inst.trans t (h (Fin.last t)) s').toReal *
                ∑ k : Fin inst.m, nextBasisBeta inst β ⟨t, ht⟩ k s' *
                  (remCap inst (fun u ↦ h u.castSucc) d k -
                    consumeCap inst (remCap inst (fun u ↦ h u.castSucc) d)
                      (inst.typeOf (h (Fin.last t))) k) := by
            refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
            simp only [consumeCap_apply, nextBasisBeta, nextBeta]
            ring
          rw [hopp]
          exact hc1.2
        · exfalso
          apply hc1
          refine ⟨hc2'.1, ?_⟩
          have hopp :
              (∑ s' : S, (inst.trans t (h (Fin.last t)) s').toReal *
                ∑ k : Fin inst.m, nextBasisBeta inst β ⟨t, ht⟩ k s' *
                  (remCap inst (fun u ↦ h u.castSucc) d k -
                    consumeCap inst (remCap inst (fun u ↦ h u.castSucc) d)
                      (inst.typeOf (h (Fin.last t))) k)) =
              ∑ s' : S, (inst.trans t (h (Fin.last t)) s').toReal *
                ∑ i : Fin inst.m, reqVal inst (inst.typeOf (h (Fin.last t))) i *
                  nextBeta inst β ⟨t, ht⟩ i s' := by
            refine Finset.sum_congr rfl fun s' _ ↦ congr_arg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
            simp only [consumeCap_apply, nextBasisBeta, nextBeta]
            ring
          rw [hopp]
          exact hc2'.2
        · rfl
        · rfl
      subst hp
      rfl

end LinearADPHeuristics

attribute [nolint defsWithUnderscore]
  posPart InCapRange IsDPFeasible dpObj dpLPVal linApproxVal nextTheta nextBeta IsADPFeasible
  adpObj adpLPVal ADPVar ADPRow adpMatrix adpRHS adpCost IsLinRelaxFeasible linearADPPolicy
  basisApproxVal nextBasisBeta basisADPPolicy

end Papers.arxiv_2305_05829
