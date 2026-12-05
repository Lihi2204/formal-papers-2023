module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander Aarts, Jacob Dentes, Manxi Wu, David
   Shmoys, "Bounding the Price-of-Fair-Sharing using Knapsack-Cover Constraints to guide
   Near-Optimal Cost-Recovery Algorithms", arXiv:2309.16914, https://arxiv.org/abs/2309.16914.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16914.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Cost-Shares from KC-LP Dual Solutions, Tightness Reductions, and LoRaWAN Reduction

Formalizes Section 4, Section 5, and Appendix A of Aarts, Dentes, Wu, and Shmoys
(`arXiv:2309.16914`):

1. **Theorem 1 (`thm:dual_cost_shares`, `main.tex:242-250`)**: every feasible `(KC-DP)` dual
   solution `y` induces nonnegative cost-shares `ξ_j = ∑_{S ⊆ F} r^S_j y^S_j` satisfying the
   core property `IsCoreFeasible` of the induced `Cslib.GameTheory.CostSharingGame U`.
2. **Corollary 1 (`main.tex:252-258`)**: any `α`-approximation integer solution `X` relative to a
   `(KC-DP)` dual solution `y` yields core cost-shares with price-of-fair-sharing at most `α`
   (lying in `InApproxCore (1 / α)` when `0 < α`).
3. **Unbounded integrality gap of the natural LP (`main.tex:203`)**: explicit 1-user, 2-facility
   Carr et al. instance showing integer and `(KC-LP)` optima equal `1` while the natural LP
   admits a solution of cost `ε + 1 / R`.
4. **Binary CIP / Set Cover reduction (`main.tex:295`)**: when `r_j = 1` and `a_ij ∈ {0, 1}`,
   `(KC-LP)` and `(KC-DP)` reduce to the standard Set Cover LP and dual LP.
5. **LoRaWAN log-probability reduction (Appendix A, `main.tex:600-608`)**: independent link
   failure probabilities `∏_{i ∈ X} (1 - ρ_i) ≤ p` are equivalent to additive covering
   constraints `∑_{i ∈ X} (-log(1 - ρ_i)) ≥ -log p`.

## Main definitions

* `Papers.arxiv_2309_16914.CIPInstance.IsNaturalLPFeasible`: natural LP relaxation
  (`0 ≤ x_i ≤ 1`, `∑_i a_ij x_i ≥ r_j`).
* `Papers.arxiv_2309_16914.carrGapInstance`: 1-user, 2-facility Carr et al. instance
  (`main.tex:203`).

## Main results

* `Papers.arxiv_2309_16914.CIPInstance.dualFeasible_inducedCostShares_core`: **Theorem 1**
  (`thm:dual_cost_shares`, `main.tex:242-250`).
* `Papers.arxiv_2309_16914.CIPInstance.kcApprox_costRecovery`,
  `Papers.arxiv_2309_16914.CIPInstance.kcApprox_inApproxCore`: **Corollary 1**
  (`main.tex:252-258`).
* `Papers.arxiv_2309_16914.carrGapInstance_minCost`,
  `Papers.arxiv_2309_16914.carrGapInstance_naturalLP`,
  `Papers.arxiv_2309_16914.carrGapInstance_kcLP_ge_one`: unbounded natural-LP gap vs exact
  `KC-LP` (`main.tex:203`).
* `Papers.arxiv_2309_16914.CIPInstance.binaryCIP_isKCPrimalFeasible_iff`,
  `Papers.arxiv_2309_16914.CIPInstance.binaryCIP_kcDual_reduces_to_setCoverDP`,
  `Papers.arxiv_2309_16914.CIPInstance.binaryCIP_setCoverDP_lifts_to_kcDual`: Set Cover LP
  reduction (`main.tex:295`).
* `Papers.arxiv_2309_16914.lorawan_packet_error_iff_cip_cover`: Appendix A packet-failure
  reduction (`main.tex:600-608`).
-/

public section

namespace Papers.arxiv_2309_16914

open Cslib.GameTheory

namespace CIPInstance

variable {F U : Type*} [Fintype F] [Fintype U]

/-! ### Theorem 1 (`thm:dual_cost_shares`, `main.tex:242-250`) and Corollary 1 -/

/-- Core inequality against any feasible solution `X` serving coalition `J` (`main.tex:267-289`):
for any `(KC-DP)` dual-feasible `y`, `∑_{j ∈ J} ξ_j ≤ c(X)`. -/
theorem dualFeasible_sum_inducedCostShares_le_solCost (I : CIPInstance F U)
    {y : Finset F → U → ℝ} (hy : I.IsKCDualFeasible y)
    {J : Finset U} {X : Finset F} (hX : I.IsFeasibleFor J X) :
    ∑ j ∈ J, I.inducedCostShares y j ≤ I.solCost X := by
  calc
    ∑ j ∈ J, I.inducedCostShares y j
        = ∑ j ∈ J, ∑ S : Finset F, I.residualReq S j * y S j := by
          refine Finset.sum_congr rfl fun j _ => I.inducedCostShares_eq_sum y j
    _ ≤ ∑ j ∈ J, ∑ S : Finset F, (∑ i ∈ X, I.residualContrib S i j) * y S j := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun S _ => ?_
          exact mul_le_mul_of_nonneg_right (I.kc_ineq_of_cover (hX j hj) S) (hy.1 S j)
    _ = ∑ j ∈ J, ∑ i ∈ X, ∑ S : Finset F, I.residualContrib S i j * y S j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ i ∈ X, ∑ j ∈ J, ∑ S : Finset F, I.residualContrib S i j * y S j :=
          Finset.sum_comm
    _ ≤ ∑ i ∈ X, ∑ j : U, ∑ S : Finset F, I.residualContrib S i j * y S j := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ => ?_
          exact Finset.sum_nonneg fun S _ => mul_nonneg (I.residualContrib_nonneg S i j) (hy.1 S j)
    _ ≤ ∑ i ∈ X, I.cost i := Finset.sum_le_sum fun i _ => hy.2 i
    _ = I.solCost X := (I.solCost_eq_sum X).symm

/-- **Theorem 1 (`thm:dual_cost_shares`, `main.tex:242-250`)**: if `y` is a `(KC-DP)`
dual-feasible solution, then the induced cost-shares `ξ_j = ∑_{S ⊆ F} r^S_j y^S_j` are
nonnegative, satisfy the core property `I.toCostSharingGame.IsCoreFeasible ξ`, and sum to
`I.kcDualObj y`. -/
theorem dualFeasible_inducedCostShares_core (I : CIPInstance F U)
    {y : Finset F → U → ℝ} (hy : I.IsKCDualFeasible y) :
    (∀ j : U, 0 ≤ I.inducedCostShares y j) ∧
      I.toCostSharingGame.IsCoreFeasible (I.inducedCostShares y) ∧
      ∑ j : U, I.inducedCostShares y j = I.kcDualObj y := by
  refine ⟨fun j => I.inducedCostShares_nonneg hy j, fun J => ?_,
    I.sum_inducedCostShares_eq_kcDualObj y⟩
  obtain ⟨X, hX, hcost⟩ := I.exists_optSolFor J
  rw [I.toCostSharingGame_cost, ← hcost]
  exact I.dualFeasible_sum_inducedCostShares_le_solCost hy hX

/-- **Corollary 1 (price-of-fair-sharing bound, `main.tex:252-258`)**: if `X` is a feasible CIP
solution and `y` is a `(KC-DP)` dual-feasible solution such that `c(X) ≤ α * kcDualObj y`, then
the induced cost-shares `ξ = I.inducedCostShares y` are nonnegative, satisfy the core property,
and satisfy `c(X) ≤ α * ∑_{j ∈ U} ξ_j` (and `c*_U ≤ α * ∑_{j ∈ U} ξ_j`). -/
theorem kcApprox_costRecovery (I : CIPInstance F U) {X : Finset F} {y : Finset F → U → ℝ}
    {α : ℝ} (hX : I.IsFeasible X) (hy : I.IsKCDualFeasible y)
    (happrox : I.solCost X ≤ α * I.kcDualObj y) :
    (∀ j : U, 0 ≤ I.inducedCostShares y j) ∧
      I.toCostSharingGame.IsCoreFeasible (I.inducedCostShares y) ∧
      I.solCost X ≤ α * ∑ j : U, I.inducedCostShares y j ∧
      I.minCost Finset.univ ≤ α * ∑ j : U, I.inducedCostShares y j := by
  obtain ⟨hnn, hcore, hsum⟩ := I.dualFeasible_inducedCostShares_core hy
  refine ⟨hnn, hcore, ?_, ?_⟩
  · rwa [hsum]
  · exact (I.minCost_le hX).trans (hsum ▸ happrox)

/-- **Corollary 1 (`(1 / α)`-approximate core form, `main.tex:252-258`)**: under the same
hypotheses with `0 < α`, the induced cost-shares lie in `InApproxCore (1 / α)` of
`I.toCostSharingGame` and recover at least `(1 / α) * c(X)`. -/
theorem kcApprox_inApproxCore (I : CIPInstance F U) {X : Finset F} {y : Finset F → U → ℝ}
    {α : ℝ} (hα : 0 < α) (hX : I.IsFeasible X) (hy : I.IsKCDualFeasible y)
    (happrox : I.solCost X ≤ α * I.kcDualObj y) :
    I.toCostSharingGame.InApproxCore (1 / α) (I.inducedCostShares y) ∧
      (1 / α) * I.solCost X ≤ ∑ j : U, I.inducedCostShares y j := by
  obtain ⟨_, hcore, hXle, hminle⟩ := I.kcApprox_costRecovery hX hy happrox
  have hXdiv : (1 / α) * I.solCost X ≤ ∑ j : U, I.inducedCostShares y j := by
    rw [one_div, inv_mul_le_iff₀ hα]
    exact hXle
  have hmindiv : (1 / α) * I.toCostSharingGame.cost Finset.univ ≤
      ∑ j : U, I.inducedCostShares y j := by
    rw [I.toCostSharingGame_cost, one_div, inv_mul_le_iff₀ hα]
    exact hminle
  exact ⟨⟨⟨hmindiv, hcore Finset.univ⟩, hcore⟩, hXdiv⟩

/-! ### Natural LP relaxation and binary CIP / Set Cover reduction (`main.tex:203, 295`) -/

/-- Feasibility of `x : F → ℝ` for the **natural LP relaxation** of a CIP (`main.tex:189, 203`):
`0 ≤ x_i ≤ 1` for all `i ∈ F` and `∑_{i ∈ F} a_ij x_i ≥ r_j` for all `j ∈ U`. -/
@[expose] def IsNaturalLPFeasible (I : CIPInstance F U) (x : F → ℝ) : Prop :=
  (∀ i : F, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ j : U, I.req j ≤ ∑ i : F, I.contrib i j * x i

/-- **Set Cover primal LP reduction (`main.tex:295`)**: when all requirements are `1` and all
contributions are binary (`0` or `1`), `(KC-LP)` feasibility reduces to the standard Set Cover
LP constraints `x_i ≥ 0` and `∑_{i ∈ F} a_ij x_i ≥ 1`. -/
theorem binaryCIP_isKCPrimalFeasible_iff (I : CIPInstance F U)
    (hr : ∀ j : U, I.req j = 1) (ha : ∀ (i : F) (j : U), I.contrib i j = 0 ∨ I.contrib i j = 1)
    (x : F → ℝ) :
    I.IsKCPrimalFeasible x ↔
      (∀ i : F, 0 ≤ x i) ∧ ∀ j : U, 1 ≤ ∑ i : F, I.contrib i j * x i := by
  constructor
  · rintro ⟨hx, hkc⟩
    refine ⟨hx, fun j => ?_⟩
    have h0 := hkc j ∅
    rw [I.residualReq_empty, hr j] at h0
    exact h0.trans <| Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (I.residualContrib_le_contrib ∅ i j) (hx i)
  · rintro ⟨hx, hsc⟩
    refine ⟨hx, fun j S => ?_⟩
    by_cases hex : ∃ i ∈ S, I.contrib i j = 1
    · obtain ⟨i₀, hi₀, ha0⟩ := hex
      have hge1 : I.req j ≤ ∑ i ∈ S, I.contrib i j := by
        rw [hr j, ← ha0]
        exact Finset.single_le_sum (fun i _ => I.contrib_nonneg i j) hi₀
      rw [(I.residualReq_eq_zero_iff S j).2 hge1]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (I.residualContrib_nonneg S i j) (hx i)
    · push Not at hex
      have hzeroS : ∀ i ∈ S, I.contrib i j = 0 := fun i hi =>
        (ha i j).resolve_right (hex i hi)
      have hsumS : ∑ i ∈ S, I.contrib i j = 0 :=
        Finset.sum_eq_zero hzeroS
      have hreqS : I.residualReq S j = 1 := by
        rw [I.residualReq_eq, hr j, hsumS, sub_zero, max_eq_left zero_le_one]
      rw [hreqS]
      have hterm : ∀ i : F, I.residualContrib S i j = I.contrib i j := by
        intro i
        by_cases hi : i ∈ S
        · rw [I.residualContrib_of_mem hi, hzeroS i hi]
        · rw [I.residualContrib_of_notMem hi, hreqS]
          rcases ha i j with h0 | h1
          · simp [h0]
          · simp [h1]
      simp_rw [hterm]
      exact hsc j

/-- **Set Cover dual LP reduction — projection (`main.tex:295`)**: when `r_j = 1` and
`a_ij ∈ {0, 1}`, any `(KC-DP)` dual-feasible `y` projects via `z_j = inducedCostShares y j` to a
standard Set Cover dual-feasible solution with the same objective value. -/
theorem binaryCIP_kcDual_reduces_to_setCoverDP (I : CIPInstance F U)
    (hr : ∀ j : U, I.req j = 1) (ha : ∀ (i : F) (j : U), I.contrib i j = 0 ∨ I.contrib i j = 1)
    {y : Finset F → U → ℝ} (hy : I.IsKCDualFeasible y) :
    (∀ j : U, 0 ≤ I.inducedCostShares y j) ∧
      (∀ i : F, ∑ j : U, I.contrib i j * I.inducedCostShares y j ≤ I.cost i) ∧
      ∑ j : U, I.inducedCostShares y j = I.kcDualObj y := by
  refine ⟨fun j => I.inducedCostShares_nonneg hy j, fun i => ?_,
    I.sum_inducedCostShares_eq_kcDualObj y⟩
  have hle := hy.2 i
  have hpoint : ∀ (j : U) (S : Finset F),
      I.contrib i j * I.residualReq S j = I.residualContrib S i j := by
    intro j S
    rcases ha i j with h0 | h1
    · rw [h0, zero_mul, I.residualContrib_eq_zero_of_contrib_eq_zero h0]
    · by_cases hi : i ∈ S
      · have hge1 : I.req j ≤ ∑ i' ∈ S, I.contrib i' j := by
          rw [hr j, ← h1]
          exact Finset.single_le_sum (fun i' _ => I.contrib_nonneg i' j) hi
        rw [I.residualContrib_of_mem hi, (I.residualReq_eq_zero_iff S j).2 hge1, mul_zero]
      · rw [h1, one_mul, I.residualContrib_of_notMem hi, h1]
        have hle1 : I.residualReq S j ≤ 1 := by
          have hanti := I.residualReq_anti (Finset.empty_subset S) j
          rwa [I.residualReq_empty, hr j] at hanti
        exact (min_eq_right hle1).symm
  calc
    ∑ j : U, I.contrib i j * I.inducedCostShares y j
        = ∑ j : U, ∑ S : Finset F, I.contrib i j * I.residualReq S j * y S j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [I.inducedCostShares_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm
    _ = ∑ j : U, ∑ S : Finset F, I.residualContrib S i j * y S j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => ?_
          rw [hpoint j S]
    _ ≤ I.cost i := hle

/-- **Set Cover dual LP reduction — lifting (`main.tex:295`)**: conversely, when `r_j = 1` and
`a_ij ∈ {0, 1}`, any standard Set Cover dual-feasible `z` lifts to `y S j = (if S = ∅ then z j
else 0)` which is `(KC-DP)` dual-feasible with `inducedCostShares y = z`. -/
theorem binaryCIP_setCoverDP_lifts_to_kcDual (I : CIPInstance F U)
    (hr : ∀ j : U, I.req j = 1) (ha : ∀ (i : F) (j : U), I.contrib i j = 0 ∨ I.contrib i j = 1)
    {z : U → ℝ} (hz_nn : ∀ j : U, 0 ≤ z j)
    (hz_feas : ∀ i : F, ∑ j : U, I.contrib i j * z j ≤ I.cost i) :
    let y : Finset F → U → ℝ := fun S j => if S.Nonempty then 0 else z j
    I.IsKCDualFeasible y ∧ I.inducedCostShares y = z := by
  intro y
  have hcontrib0 : ∀ (i : F) (j : U), I.residualContrib ∅ i j = I.contrib i j := by
    intro i j
    rw [I.residualContrib_of_notMem (Finset.notMem_empty i), I.residualReq_empty, hr j]
    rcases ha i j with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨⟨fun S j => ?_, fun i => ?_⟩, ?_⟩
  · dsimp only [y]
    split_ifs
    · exact le_rfl
    · exact hz_nn j
  · have hsum : ∑ j : U, ∑ S : Finset F, I.residualContrib S i j * y S j =
        ∑ j : U, I.contrib i j * z j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (∅ : Finset F)]
      · simp [y, hcontrib0 i j]
      · intro S _ hS
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
        simp [y, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum]
    exact hz_feas i
  · ext j
    rw [I.inducedCostShares_eq_sum, Finset.sum_eq_single (∅ : Finset F)]
    · simp [y, hr j]
    · intro S _ hS
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
      simp [y, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

end CIPInstance

/-! ### Carr et al. (1999) unbounded natural-LP integrality gap (`main.tex:203`) -/

/-- The 1-user, 2-facility CIP instance of Carr, Fleischer, Leung, and Phillips (`main.tex:203`):
requirement `R > 1`, facility `0` gives contribution `R - 1` at small cost `ε > 0`, and facility
`1` gives full contribution `R` at cost `1`. -/
def carrGapInstance (R ε : ℝ) (hR : 1 < R) (hε : 0 < ε) : CIPInstance (Fin 2) (Fin 1) where
  cost i := if i = 0 then ε else 1
  req _ := R
  contrib i _ := if i = 0 then R - 1 else R
  cost_pos i := by
    fin_cases i
    · exact hε
    · exact zero_lt_one
  req_pos _ := by linarith
  contrib_nonneg i _ := by fin_cases i <;> dsimp <;> linarith
  feasible _ := by
    rw [Fin.sum_univ_two]
    dsimp
    linarith

/-- In the Carr et al. instance, the integer optimum is `1` (facility `1` alone) (`main.tex:203`).
-/
theorem carrGapInstance_minCost (R ε : ℝ) (hR : 1 < R) (hε : 0 < ε) :
    (carrGapInstance R ε hR hε).minCost Finset.univ = 1 := by
  let I := carrGapInstance R ε hR hε
  have h1_feas : I.IsFeasibleFor Finset.univ ({(1 : Fin 2)} : Finset (Fin 2)) := by
    intro j _
    fin_cases j
    simp [I, carrGapInstance]
  have hle : I.minCost Finset.univ ≤ 1 := by
    calc
      I.minCost Finset.univ ≤ I.solCost ({(1 : Fin 2)} : Finset (Fin 2)) := I.minCost_le h1_feas
      _ = 1 := by simp [CIPInstance.solCost_eq_sum, I, carrGapInstance]
  refine le_antisymm hle ?_
  obtain ⟨X, hX, hcost⟩ := I.exists_optSolFor Finset.univ
  rw [← hcost]
  have h1_mem : (1 : Fin 2) ∈ X := by
    by_contra h1
    have hsub : X ⊆ ({(0 : Fin 2)} : Finset (Fin 2)) := by
      intro i hi
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · exact False.elim (h1 hi)
    have hcov := hX 0 (Finset.mem_univ 0)
    have hle_sum : ∑ i ∈ X, I.contrib i 0 ≤ ∑ i ∈ ({(0 : Fin 2)} : Finset (Fin 2)), I.contrib i 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => I.contrib_nonneg i 0
    simp only [Finset.sum_singleton, I, carrGapInstance, ↓reduceIte] at hcov hle_sum
    linarith
  have hcost1 : I.cost 1 ≤ I.solCost X := by
    rw [I.solCost_eq_sum]
    exact Finset.single_le_sum (fun i _ => I.cost_nonneg i) h1_mem
  simpa [I, carrGapInstance] using hcost1

/-- The natural LP relaxation of `carrGapInstance` admits the fractional solution `(1, 1 / R)` of
cost `ε + 1 / R`, giving an unbounded integrality gap as `R → ∞` and `ε → 0` (`main.tex:203`). -/
theorem carrGapInstance_naturalLP (R ε : ℝ) (hR : 1 < R) (hε : 0 < ε) :
    let I := carrGapInstance R ε hR hε
    let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 1 / R
    I.IsNaturalLPFeasible x ∧ I.kcPrimalObj x = ε + 1 / R := by
  intro I x
  have hRpos : 0 < R := by linarith
  refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
  · fin_cases i
    · simp [x]
    · change 0 ≤ x 1 ∧ x 1 ≤ 1
      have h1 : x 1 = 1 / R := by simp [x]
      rw [h1, one_div]
      exact ⟨inv_nonneg.2 hRpos.le, inv_le_one_of_one_le₀ hR.le⟩
  · fin_cases j
    rw [Fin.sum_univ_two]
    simp only [I, x, carrGapInstance, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one]
    have hmul : R * (1 / R) = 1 := by field_simp
    linarith
  · rw [I.kcPrimalObj_eq_sum, Fin.sum_univ_two]
    simp [I, x, carrGapInstance]

/-- Every `(KC-LP)` feasible solution for `carrGapInstance` has cost at least `1`, closing the
integrality gap completely (`main.tex:203-216`). -/
theorem carrGapInstance_kcLP_ge_one (R ε : ℝ) (hR : 1 < R) (hε : 0 < ε) {x : Fin 2 → ℝ}
    (hx : (carrGapInstance R ε hR hε).IsKCPrimalFeasible x) :
    1 ≤ (carrGapInstance R ε hR hε).kcPrimalObj x := by
  let I := carrGapInstance R ε hR hε
  let S : Finset (Fin 2) := {0}
  have hrS : I.residualReq S 0 = 1 := by
    rw [I.residualReq_eq]
    simp only [S, Finset.sum_singleton, I, carrGapInstance, ↓reduceIte]
    have hsub : R - (R - 1) = 1 := by ring
    rw [hsub, max_eq_left zero_le_one]
  have ha1 : I.residualContrib S 1 0 = 1 := by
    have h1not : (1 : Fin 2) ∉ S := by simp [S]
    rw [I.residualContrib_of_notMem h1not, hrS]
    simp only [I, carrGapInstance, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact min_eq_right hR.le
  have hkc := hx.2 0 S
  rw [hrS, Fin.sum_univ_two, I.residualContrib_of_mem (Finset.mem_singleton_self 0), ha1,
    zero_mul, zero_add, one_mul] at hkc
  rw [I.kcPrimalObj_eq_sum, Fin.sum_univ_two]
  have h0 : 0 ≤ I.cost 0 * x 0 := mul_nonneg (I.cost_nonneg 0) (hx.1 0)
  have h1 : I.cost 1 = 1 := by simp [I, carrGapInstance]
  rw [h1, one_mul]
  linarith

/-! ### Appendix A: LoRaWAN packet-failure log reduction (`main.tex:600-608`) -/

/-- **LoRaWAN packet-failure reduction (Appendix A, `main.tex:600-608`)**: for independent link
reception probabilities `ρ_i ∈ [0, 1)` and maximum allowable packet failure rate `p ∈ (0, 1)`,
the multiplicative failure constraint `∏_{i ∈ X} (1 - ρ_i) ≤ p` is equivalent to the additive
covering constraint `∑_{i ∈ X} (-log(1 - ρ_i)) ≥ -log p`, with nonnegative contributions
`-log(1 - ρ_i) ≥ 0` and positive requirement `-log p > 0`. -/
theorem lorawan_packet_error_iff_cip_cover {F : Type*} (X : Finset F) (ρ : F → ℝ) {p : ℝ}
    (hp_pos : 0 < p) (hp_lt : p < 1) (hρ : ∀ i ∈ X, 0 ≤ ρ i ∧ ρ i < 1) :
    (∀ i ∈ X, 0 ≤ -Real.log (1 - ρ i)) ∧
      0 < -Real.log p ∧
      (∏ i ∈ X, (1 - ρ i) ≤ p ↔ -Real.log p ≤ ∑ i ∈ X, -Real.log (1 - ρ i)) := by
  have hpos_term : ∀ i ∈ X, 0 < 1 - ρ i := fun i hi => sub_pos.2 (hρ i hi).2
  have hle1_term : ∀ i ∈ X, 1 - ρ i ≤ 1 := fun i hi => by linarith [(hρ i hi).1]
  have hprod_pos : 0 < ∏ i ∈ X, (1 - ρ i) := Finset.prod_pos hpos_term
  have hlog_prod : Real.log (∏ i ∈ X, (1 - ρ i)) = ∑ i ∈ X, Real.log (1 - ρ i) :=
    Real.log_prod fun i hi => (hpos_term i hi).ne'
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · exact neg_nonneg.2 (Real.log_nonpos (hpos_term i hi).le (hle1_term i hi))
  · exact neg_pos.2 (Real.log_neg hp_pos hp_lt)
  · rw [← Real.log_le_log_iff hprod_pos hp_pos, hlog_prod, Finset.sum_neg_distrib, neg_le_neg_iff]

end Papers.arxiv_2309_16914
