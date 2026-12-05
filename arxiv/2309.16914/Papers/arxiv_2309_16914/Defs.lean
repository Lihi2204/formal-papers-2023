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

public import CslibFrontier.GameTheory.Cooperative.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Covering Integer Programs, Knapsack-Cover Constraints, and Cost-Sharing Games

Core definitions and basic structural API for the formalization of Aarts, Dentes, Wu, and Shmoys,
*Bounding the Price-of-Fair-Sharing using Knapsack-Cover Constraints to guide Near-Optimal
Cost-Recovery Algorithms* (`arXiv:2309.16914`).

## Main definitions

* `Papers.arxiv_2309_16914.CIPInstance`: a feasible binary covering integer program
  `(F, U, c, r, A)` with `c_i > 0`, `r_j > 0`, and `a_ij ≥ 0` (`main.tex:158-162`).
* `Papers.arxiv_2309_16914.CIPInstance.IsFeasibleFor`,
  `Papers.arxiv_2309_16914.CIPInstance.IsFeasible`,
  `Papers.arxiv_2309_16914.CIPInstance.solCost`,
  `Papers.arxiv_2309_16914.CIPInstance.minCost`: coalition feasibility, integer solution cost,
  and minimum coalition service cost `c*_J` (`main.tex:161, 175`).
* `Papers.arxiv_2309_16914.CIPInstance.toCostSharingGame`: canonical
  `Cslib.GameTheory.CostSharingGame U` with coalition cost `c*_J`.
* `Papers.arxiv_2309_16914.CIPInstance.residualReq`,
  `Papers.arxiv_2309_16914.CIPInstance.residualContrib`: residual requirements `r^S_j` and
  residual contributions `a^S_ij` (`main.tex:206-208`).
* `Papers.arxiv_2309_16914.CIPInstance.IsKCPrimalFeasible`,
  `Papers.arxiv_2309_16914.CIPInstance.IsKCDualFeasible`,
  `Papers.arxiv_2309_16914.CIPInstance.kcDualObj`,
  `Papers.arxiv_2309_16914.CIPInstance.inducedCostShares`: strengthened knapsack-cover primal
  `(KC-LP)` (`main.tex:218-222`), dual `(KC-DP)` (`main.tex:224-228`), and dual-induced
  cost-shares (`main.tex:246-248`).
* `Papers.arxiv_2309_16914.CIPInstance.colSparsityOn`,
  `Papers.arxiv_2309_16914.CIPInstance.colSparsity`,
  `Papers.arxiv_2309_16914.CIPInstance.rowSparsity`: column sparsity `Δ` and row sparsity `Γ`
  (`main.tex:230`).

## Main results

* `Papers.arxiv_2309_16914.CIPInstance.toCostSharingGame_isNonneg`,
  `Papers.arxiv_2309_16914.CIPInstance.toCostSharingGame_isSubadditive`: the induced CIP
  cost-sharing game is nonnegative and subadditive.
* `Papers.arxiv_2309_16914.CIPInstance.isFeasibleFor_iff_kc`: validity and equivalence of the
  knapsack-cover inequalities for integer solutions (`main.tex:210-214, 281-284`).
* `Papers.arxiv_2309_16914.CIPInstance.kcDualObj_le_primalObj`: weak LP duality between
  `(KC-LP)` and `(KC-DP)`.
-/

public section

namespace Papers.arxiv_2309_16914

open Cslib.GameTheory

/-- A feasible binary **Covering Integer Program (CIP)** `(F, U, c, r, A)` (`main.tex:158-162`):
a finite set of potential facilities `F` with strictly positive opening costs `cost i > 0`, a
finite set of users `U` with strictly positive service requirements `req j > 0`, and nonnegative
coverage contributions `contrib i j ≥ 0` such that opening all facilities satisfies every user. -/
@[ext]
structure CIPInstance (F U : Type*) [Fintype F] [Fintype U] where
  /-- Opening cost `c_i > 0` of facility `i`. -/
  cost : F → ℝ
  /-- Service requirement `r_j > 0` of user `j`. -/
  req : U → ℝ
  /-- Nonnegative coverage contribution `a_ij ≥ 0` of facility `i` to user `j`. -/
  contrib : F → U → ℝ
  /-- Every facility has strictly positive opening cost (`main.tex:158`). -/
  cost_pos : ∀ i : F, 0 < cost i
  /-- Every user has strictly positive service requirement (`main.tex:158`). -/
  req_pos : ∀ j : U, 0 < req j
  /-- All facility-user contributions are nonnegative (`main.tex:158`). -/
  contrib_nonneg : ∀ (i : F) (j : U), 0 ≤ contrib i j
  /-- Global feasibility: opening all facilities meets every user's requirement. -/
  feasible : ∀ j : U, req j ≤ ∑ i : F, contrib i j

namespace CIPInstance

variable {F U : Type*} [Fintype F] [Fintype U]

/-- Opening costs are nonnegative. -/
theorem cost_nonneg (I : CIPInstance F U) (i : F) : 0 ≤ I.cost i :=
  (I.cost_pos i).le

/-- Service requirements are nonnegative. -/
theorem req_nonneg (I : CIPInstance F U) (j : U) : 0 ≤ I.req j :=
  (I.req_pos j).le

/-! ### Integer solutions, coalition costs, and the induced cost-sharing game -/

/-- Total cost `c(X) = ∑_{i ∈ X} c_i` of opening a set of facilities `X ⊆ F`. -/
def solCost (I : CIPInstance F U) (X : Finset F) : ℝ :=
  ∑ i ∈ X, I.cost i

/-- Formula for `solCost` as a finite sum over `X`. -/
theorem solCost_eq_sum (I : CIPInstance F U) (X : Finset F) :
    I.solCost X = ∑ i ∈ X, I.cost i := by
  rfl

/-- The empty facility selection has cost `0`. -/
@[simp]
theorem solCost_empty (I : CIPInstance F U) : I.solCost ∅ = 0 := by
  simp [solCost]

/-- Adding a new facility increases `solCost` by its opening cost. -/
theorem solCost_insert [DecidableEq F] (I : CIPInstance F U) {i : F} {X : Finset F}
    (hi : i ∉ X) : I.solCost (insert i X) = I.cost i + I.solCost X := by
  simp [solCost, Finset.sum_insert hi]

/-- Every facility selection has nonnegative cost. -/
theorem solCost_nonneg (I : CIPInstance F U) (X : Finset F) : 0 ≤ I.solCost X :=
  Finset.sum_nonneg fun i _ => I.cost_nonneg i

/-- `solCost` is monotone with respect to subset inclusion. -/
@[gcongr]
theorem solCost_mono (I : CIPInstance F U) {X Y : Finset F} (hXY : X ⊆ Y) :
    I.solCost X ≤ I.solCost Y :=
  Finset.sum_le_sum_of_subset_of_nonneg hXY fun i _ _ => I.cost_nonneg i

/-- `solCost` is subadditive under binary union. -/
theorem solCost_union_le [DecidableEq F] (I : CIPInstance F U) (X Y : Finset F) :
    I.solCost (X ∪ Y) ≤ I.solCost X + I.solCost Y := by
  unfold solCost
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg (s := X ∩ Y) fun i _ => I.cost_nonneg i]

/-- `solCost` is subadditive under finite `biUnion`. -/
theorem solCost_biUnion_le [DecidableEq F] {ι : Type*} (I : CIPInstance F U)
    (s : Finset ι) (f : ι → Finset F) :
    I.solCost (s.biUnion f) ≤ ∑ a ∈ s, I.solCost (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (I.solCost_union_le (f a) (s.biUnion f)).trans (add_le_add le_rfl ih)

/-- A facility subset `X ⊆ F` is **feasible for user coalition `J ⊆ U`** if it covers every user
`j ∈ J`: `∑_{i ∈ X} a_ij ≥ r_j`. -/
@[expose] def IsFeasibleFor (I : CIPInstance F U) (J : Finset U) (X : Finset F) : Prop :=
  ∀ j ∈ J, I.req j ≤ ∑ i ∈ X, I.contrib i j

/-- A facility subset `X ⊆ F` is **feasible** for the full CIP if it covers every user `j ∈ U`
(`main.tex:161`). -/
@[expose] def IsFeasible (I : CIPInstance F U) (X : Finset F) : Prop :=
  I.IsFeasibleFor Finset.univ X

/-- Opening all facilities is feasible for every coalition `J`. -/
theorem isFeasibleFor_univ (I : CIPInstance F U) (J : Finset U) :
    I.IsFeasibleFor J Finset.univ :=
  fun j _ => I.feasible j

/-- Every facility subset is feasible for the empty coalition. -/
theorem isFeasibleFor_empty (I : CIPInstance F U) (X : Finset F) :
    I.IsFeasibleFor ∅ X :=
  fun _ hj => False.elim (Finset.notMem_empty _ hj)

/-- Feasibility is preserved under enlarging the facility set. -/
theorem IsFeasibleFor.mono {I : CIPInstance F U} {J : Finset U} {X Y : Finset F}
    (hX : I.IsFeasibleFor J X) (hXY : X ⊆ Y) : I.IsFeasibleFor J Y :=
  fun j hj => (hX j hj).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg hXY fun i _ _ => I.contrib_nonneg i j

/-- Feasibility is preserved under shrinking the user coalition. -/
theorem IsFeasibleFor.anti_users {I : CIPInstance F U} {J₁ J₂ : Finset U} {X : Finset F}
    (hX : I.IsFeasibleFor J₂ X) (hJ : J₁ ⊆ J₂) : I.IsFeasibleFor J₁ X :=
  fun j hj => hX j (hJ hj)

/-- The union of feasible solutions for `J₁` and `J₂` is feasible for `J₁ ∪ J₂`. -/
theorem IsFeasibleFor.union [DecidableEq F] [DecidableEq U] {I : CIPInstance F U}
    {J₁ J₂ : Finset U} {X₁ X₂ : Finset F}
    (h₁ : I.IsFeasibleFor J₁ X₁) (h₂ : I.IsFeasibleFor J₂ X₂) :
    I.IsFeasibleFor (J₁ ∪ J₂) (X₁ ∪ X₂) := by
  intro j hj
  rcases Finset.mem_union.1 hj with hj₁ | hj₂
  · exact h₁.mono Finset.subset_union_left j hj₁
  · exact h₂.mono Finset.subset_union_right j hj₂

/-- Finite set of all facility subsets feasible for coalition `J`. -/
noncomputable def feasibleSols (I : CIPInstance F U) (J : Finset U) : Finset (Finset F) := by
  classical
  exact Finset.univ.filter (I.IsFeasibleFor J)

/-- Membership characterization for `feasibleSols`. -/
theorem mem_feasibleSols (I : CIPInstance F U) (J : Finset U) (X : Finset F) :
    X ∈ I.feasibleSols J ↔ I.IsFeasibleFor J X := by
  classical
  simp [feasibleSols]

/-- Every coalition `J` admits at least one feasible facility subset (namely `Finset.univ`). -/
theorem feasibleSols_nonempty (I : CIPInstance F U) (J : Finset U) :
    (I.feasibleSols J).Nonempty :=
  ⟨Finset.univ, (I.mem_feasibleSols J Finset.univ).2 (I.isFeasibleFor_univ J)⟩

/-- Minimum integer cost `c*_J` of serving user coalition `J ⊆ U` (`main.tex:161, 175`). -/
noncomputable def minCost (I : CIPInstance F U) (J : Finset U) : ℝ :=
  (I.feasibleSols J).inf' (I.feasibleSols_nonempty J) I.solCost

/-- `minCost J` is at most the cost of any feasible solution `X` for `J`. -/
theorem minCost_le (I : CIPInstance F U) {J : Finset U} {X : Finset F}
    (hX : I.IsFeasibleFor J X) : I.minCost J ≤ I.solCost X :=
  Finset.inf'_le I.solCost ((I.mem_feasibleSols J X).2 hX)

/-- Every coalition `J` has an optimal feasible integer solution `X*_J` attaining `minCost J`. -/
theorem exists_optSolFor (I : CIPInstance F U) (J : Finset U) :
    ∃ X : Finset F, I.IsFeasibleFor J X ∧ I.solCost X = I.minCost J := by
  obtain ⟨X, hX, heq⟩ := Finset.exists_mem_eq_inf' (I.feasibleSols_nonempty J) I.solCost
  exact ⟨X, (I.mem_feasibleSols J X).1 hX, heq.symm⟩

/-- Every coalition's minimum service cost is nonnegative. -/
theorem minCost_nonneg (I : CIPInstance F U) (J : Finset U) : 0 ≤ I.minCost J := by
  obtain ⟨X, _, hX⟩ := I.exists_optSolFor J
  rw [← hX]
  exact I.solCost_nonneg X

/-- Serving the empty coalition costs `0`. -/
@[simp]
theorem minCost_empty (I : CIPInstance F U) : I.minCost ∅ = 0 := by
  refine le_antisymm ?_ (I.minCost_nonneg ∅)
  calc
    I.minCost ∅ ≤ I.solCost ∅ := I.minCost_le (I.isFeasibleFor_empty ∅)
    _ = 0 := I.solCost_empty

/-- Minimum service cost is monotone in the user coalition. -/
@[gcongr]
theorem minCost_mono (I : CIPInstance F U) {J₁ J₂ : Finset U} (hJ : J₁ ⊆ J₂) :
    I.minCost J₁ ≤ I.minCost J₂ := by
  obtain ⟨X, hX, hcost⟩ := I.exists_optSolFor J₂
  rw [← hcost]
  exact I.minCost_le (hX.anti_users hJ)

/-- Minimum service cost is subadditive across user coalitions. -/
theorem minCost_union_le [DecidableEq U] (I : CIPInstance F U) (J₁ J₂ : Finset U) :
    I.minCost (J₁ ∪ J₂) ≤ I.minCost J₁ + I.minCost J₂ := by
  classical
  obtain ⟨X₁, hX₁, hc₁⟩ := I.exists_optSolFor J₁
  obtain ⟨X₂, hX₂, hc₂⟩ := I.exists_optSolFor J₂
  calc
    I.minCost (J₁ ∪ J₂) ≤ I.solCost (X₁ ∪ X₂) := I.minCost_le (hX₁.union hX₂)
    _ ≤ I.solCost X₁ + I.solCost X₂ := I.solCost_union_le X₁ X₂
    _ = I.minCost J₁ + I.minCost J₂ := by rw [hc₁, hc₂]

/-- Canonical cooperative **cost-sharing game** `Cslib.GameTheory.CostSharingGame U` induced by
a CIP instance, assigning coalition `J` its optimal service cost `c*_J = I.minCost J`. -/
noncomputable def toCostSharingGame (I : CIPInstance F U) : CostSharingGame U where
  cost := I.minCost
  cost_empty := I.minCost_empty

/-- The coalition cost in `I.toCostSharingGame` is `I.minCost`. -/
@[simp]
theorem toCostSharingGame_cost (I : CIPInstance F U) (J : Finset U) :
    I.toCostSharingGame.cost J = I.minCost J := by
  rfl

/-- The CIP cost-sharing game has nonnegative coalition costs. -/
theorem toCostSharingGame_isNonneg (I : CIPInstance F U) :
    I.toCostSharingGame.IsNonneg :=
  fun J => I.minCost_nonneg J

/-- The CIP cost-sharing game is subadditive. -/
theorem toCostSharingGame_isSubadditive [DecidableEq U] (I : CIPInstance F U) :
    I.toCostSharingGame.IsSubadditive :=
  fun J₁ J₂ _ => I.minCost_union_le J₁ J₂

/-! ### Residual requirements and residual contributions (`main.tex:206-208`) -/

/-- **Residual requirement** `r^S_j = max(r_j - ∑_{i ∈ S} a_ij, 0)` of user `j` given already
built facilities `S ⊆ F` (`main.tex:206`). -/
def residualReq (I : CIPInstance F U) (S : Finset F) (j : U) : ℝ :=
  max (I.req j - ∑ i ∈ S, I.contrib i j) 0

/-- Expansion of `residualReq`. -/
theorem residualReq_eq (I : CIPInstance F U) (S : Finset F) (j : U) :
    I.residualReq S j = max (I.req j - ∑ i ∈ S, I.contrib i j) 0 := by
  rfl

/-- Residual requirements are always nonnegative. -/
theorem residualReq_nonneg (I : CIPInstance F U) (S : Finset F) (j : U) :
    0 ≤ I.residualReq S j :=
  le_max_right _ _

/-- At `S = ∅`, the residual requirement equals `r_j`. -/
@[simp]
theorem residualReq_empty (I : CIPInstance F U) (j : U) :
    I.residualReq ∅ j = I.req j := by
  simp only [residualReq, Finset.sum_empty, sub_zero, max_eq_left (I.req_nonneg j)]

/-- Residual requirement vanishes iff `S` already covers user `j`. -/
theorem residualReq_eq_zero_iff (I : CIPInstance F U) (S : Finset F) (j : U) :
    I.residualReq S j = 0 ↔ I.req j ≤ ∑ i ∈ S, I.contrib i j := by
  simp only [residualReq, max_eq_right_iff, sub_nonpos]

/-- Residual requirement is strictly positive iff `S` does not yet cover user `j`. -/
theorem residualReq_pos_iff (I : CIPInstance F U) (S : Finset F) (j : U) :
    0 < I.residualReq S j ↔ ∑ i ∈ S, I.contrib i j < I.req j := by
  simp only [residualReq, lt_max_iff, lt_self_iff_false, or_false, sub_pos]

/-- When `r^S_j > 0`, `r^S_j = r_j - ∑_{i ∈ S} a_ij`. -/
theorem residualReq_of_pos (I : CIPInstance F U) {S : Finset F} {j : U}
    (h : 0 < I.residualReq S j) :
    I.residualReq S j = I.req j - ∑ i ∈ S, I.contrib i j := by
  have hlt : ∑ i ∈ S, I.contrib i j < I.req j := (I.residualReq_pos_iff S j).1 h
  exact max_eq_left (sub_nonneg.2 hlt.le)

/-- Residual requirement is antitone in the built facility set `S`. -/
theorem residualReq_anti (I : CIPInstance F U) {S T : Finset F} (hST : S ⊆ T) (j : U) :
    I.residualReq T j ≤ I.residualReq S j := by
  have hsum : ∑ i ∈ S, I.contrib i j ≤ ∑ i ∈ T, I.contrib i j :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ => I.contrib_nonneg i j
  exact max_le_max_right 0 (sub_le_sub_left hsum (I.req j))

/-- **Residual contribution** `a^S_ij = 0` if `i ∈ S` and `min(a_ij, r^S_j)` if `i ∉ S`
(`main.tex:208`). -/
noncomputable def residualContrib (I : CIPInstance F U) (S : Finset F) (i : F) (j : U) : ℝ := by
  classical
  exact if i ∈ S then 0 else min (I.contrib i j) (I.residualReq S j)

/-- Residual contribution is `0` for any facility already in `S`. -/
@[simp]
theorem residualContrib_of_mem (I : CIPInstance F U) {S : Finset F} {i : F}
    (hi : i ∈ S) (j : U) : I.residualContrib S i j = 0 := by
  classical
  simp [residualContrib, hi]

/-- Residual contribution for `i ∉ S` is `min(a_ij, r^S_j)`. -/
theorem residualContrib_of_notMem (I : CIPInstance F U) {S : Finset F} {i : F}
    (hi : i ∉ S) (j : U) :
    I.residualContrib S i j = min (I.contrib i j) (I.residualReq S j) := by
  classical
  simp [residualContrib, hi]

/-- Residual contributions are always nonnegative. -/
theorem residualContrib_nonneg (I : CIPInstance F U) (S : Finset F) (i : F) (j : U) :
    0 ≤ I.residualContrib S i j := by
  classical
  by_cases hi : i ∈ S
  · simp [hi]
  · rw [I.residualContrib_of_notMem hi]
    exact le_min (I.contrib_nonneg i j) (I.residualReq_nonneg S j)

/-- Residual contribution never exceeds the raw contribution `a_ij`. -/
theorem residualContrib_le_contrib (I : CIPInstance F U) (S : Finset F) (i : F) (j : U) :
    I.residualContrib S i j ≤ I.contrib i j := by
  classical
  by_cases hi : i ∈ S
  · rw [I.residualContrib_of_mem hi]
    exact I.contrib_nonneg i j
  · rw [I.residualContrib_of_notMem hi]
    exact min_le_left _ _

/-- Residual contribution never exceeds the residual requirement `r^S_j`. -/
theorem residualContrib_le_residualReq (I : CIPInstance F U) (S : Finset F) (i : F) (j : U) :
    I.residualContrib S i j ≤ I.residualReq S j := by
  classical
  by_cases hi : i ∈ S
  · rw [I.residualContrib_of_mem hi]
    exact I.residualReq_nonneg S j
  · rw [I.residualContrib_of_notMem hi]
    exact min_le_right _ _

/-- If `a_ij = 0`, then every residual contribution `a^S_ij` is `0`. -/
theorem residualContrib_eq_zero_of_contrib_eq_zero (I : CIPInstance F U)
    {S : Finset F} {i : F} {j : U} (ha : I.contrib i j = 0) :
    I.residualContrib S i j = 0 :=
  le_antisymm ((I.residualContrib_le_contrib S i j).trans_eq ha)
    (I.residualContrib_nonneg S i j)

/-- If `i ∉ S`, `a_ij > 0`, and `r^S_j > 0`, then `a^S_ij > 0`. -/
theorem residualContrib_pos_of_notMem (I : CIPInstance F U) {S : Finset F} {i : F} {j : U}
    (hi : i ∉ S) (ha : 0 < I.contrib i j) (hr : 0 < I.residualReq S j) :
    0 < I.residualContrib S i j := by
  rw [I.residualContrib_of_notMem hi]
  exact lt_min ha hr

/-- Dropping elements of `S` from a sum of `residualContrib S i j * w i` leaves the sum
unchanged because `a^S_ij = 0` for `i ∈ S`. -/
theorem sum_sdiff_residualContrib_mul [DecidableEq F] (I : CIPInstance F U)
    (X S : Finset F) (j : U) (w : F → ℝ) :
    ∑ i ∈ X \ S, I.residualContrib S i j * w i = ∑ i ∈ X, I.residualContrib S i j * w i := by
  refine Finset.sum_subset Finset.sdiff_subset fun i hiX hiNot => ?_
  have hiS : i ∈ S := by
    by_contra h
    exact hiNot (Finset.mem_sdiff.2 ⟨hiX, h⟩)
  simp [hiS]

/-- Restricting a sum over subsets `S : Finset F` to `S ⊆ F \ {i}` leaves
`∑ S, a^S_ij * w S` unchanged because `a^S_ij = 0` whenever `i ∈ S`. -/
theorem sum_powerset_erase_residualContrib_mul [DecidableEq F] (I : CIPInstance F U)
    (i : F) (j : U) (w : Finset F → ℝ) :
    ∑ S ∈ (Finset.univ.erase i).powerset, I.residualContrib S i j * w S =
      ∑ S : Finset F, I.residualContrib S i j * w S := by
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  have hiS : i ∈ S := by
    by_contra hi
    apply hS
    rw [Finset.mem_powerset]
    intro x hx
    exact Finset.mem_erase.2 ⟨fun hxi => hi (hxi ▸ hx), Finset.mem_univ x⟩
  simp [hiS]

/-- Dropping elements of `S` from `∑ i ∈ X, a^S_ij` leaves the sum unchanged. -/
theorem sum_sdiff_residualContrib [DecidableEq F] (I : CIPInstance F U)
    (X S : Finset F) (j : U) :
    ∑ i ∈ X \ S, I.residualContrib S i j = ∑ i ∈ X, I.residualContrib S i j := by
  simpa only [mul_one] using I.sum_sdiff_residualContrib_mul X S j (fun _ => 1)

/-! ### Validity of knapsack-cover inequalities (`main.tex:210-214, 281-284`) -/

/-- **Validity of knapsack-cover inequalities** (`eq:knapsack-cover`, `main.tex:212`, and
`eq:proof_step2`, `main.tex:283`): if `X` covers user `j`, then for every `S ⊆ F`,
`∑_{i ∈ X} a^S_ij ≥ r^S_j`. -/
theorem kc_ineq_of_cover (I : CIPInstance F U) {X : Finset F} {j : U}
    (hcover : I.req j ≤ ∑ i ∈ X, I.contrib i j) (S : Finset F) :
    I.residualReq S j ≤ ∑ i ∈ X, I.residualContrib S i j := by
  classical
  rw [← I.sum_sdiff_residualContrib X S j]
  by_cases hex : ∃ i ∈ X \ S, I.residualReq S j ≤ I.contrib i j
  · obtain ⟨i₀, hi₀, hle⟩ := hex
    have hi₀_notS : i₀ ∉ S := (Finset.mem_sdiff.1 hi₀).2
    have hterm : I.residualReq S j = I.residualContrib S i₀ j := by
      rw [I.residualContrib_of_notMem hi₀_notS, min_eq_right hle]
    rw [hterm]
    exact Finset.single_le_sum (fun i _ => I.residualContrib_nonneg S i j) hi₀
  · push Not at hex
    have hsum_eq : ∑ i ∈ X \ S, I.residualContrib S i j = ∑ i ∈ X \ S, I.contrib i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [I.residualContrib_of_notMem (Finset.mem_sdiff.1 hi).2, min_eq_left (hex i hi).le]
    rw [hsum_eq]
    have hsplit : ∑ i ∈ X \ S, I.contrib i j + ∑ i ∈ X ∩ S, I.contrib i j =
        ∑ i ∈ X, I.contrib i j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter X S), Finset.sdiff_union_inter]
    have hinter : ∑ i ∈ X ∩ S, I.contrib i j ≤ ∑ i ∈ S, I.contrib i j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun i _ _ => I.contrib_nonneg i j
    have hnonneg : 0 ≤ ∑ i ∈ X \ S, I.contrib i j :=
      Finset.sum_nonneg fun i _ => I.contrib_nonneg i j
    rw [I.residualReq_eq]
    exact max_le (by linarith) hnonneg

/-- `X \ S` formulation of `kc_ineq_of_cover` (`eq:proof_step2`, `main.tex:283`). -/
theorem kc_ineq_sdiff_of_cover [DecidableEq F] (I : CIPInstance F U) {X : Finset F} {j : U}
    (hcover : I.req j ≤ ∑ i ∈ X, I.contrib i j) (S : Finset F) :
    I.residualReq S j ≤ ∑ i ∈ X \ S, I.residualContrib S i j := by
  rw [I.sum_sdiff_residualContrib]
  exact I.kc_ineq_of_cover hcover S

/-- Adding knapsack-cover inequalities does not change integer feasibility (`main.tex:214`):
`X` is feasible for coalition `J` iff `∑_{i ∈ X} a^S_ij ≥ r^S_j` for all `j ∈ J` and `S ⊆ F`. -/
theorem isFeasibleFor_iff_kc (I : CIPInstance F U) (J : Finset U) (X : Finset F) :
    I.IsFeasibleFor J X ↔
      ∀ j ∈ J, ∀ S : Finset F, I.residualReq S j ≤ ∑ i ∈ X, I.residualContrib S i j := by
  refine ⟨fun hX j hj S => I.kc_ineq_of_cover (hX j hj) S, fun hkc j hj => ?_⟩
  have h0 := hkc j hj ∅
  rw [I.residualReq_empty] at h0
  exact h0.trans <| Finset.sum_le_sum fun i _ => I.residualContrib_le_contrib ∅ i j

/-! ### Strengthened primal `(KC-LP)`, dual `(KC-DP)`, and induced cost-shares -/

/-- Primal objective `∑_{i ∈ F} c_i x_i` of `(KC-LP)` (`main.tex:219`). -/
def kcPrimalObj (I : CIPInstance F U) (x : F → ℝ) : ℝ :=
  ∑ i : F, I.cost i * x i

/-- Formula for `kcPrimalObj`. -/
theorem kcPrimalObj_eq_sum (I : CIPInstance F U) (x : F → ℝ) :
    I.kcPrimalObj x = ∑ i : F, I.cost i * x i := by
  rfl

/-- Evaluating `kcPrimalObj` on a `{0, 1}` indicator recovers `solCost`. -/
theorem kcPrimalObj_indicator [DecidableEq F] (I : CIPInstance F U) (X : Finset F) :
    I.kcPrimalObj (fun i => if i ∈ X then (1 : ℝ) else 0) = I.solCost X := by
  simp only [kcPrimalObj, solCost, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Feasibility of `x : F → ℝ` for the strengthened linear program `(KC-LP)` (`main.tex:218-222`):
`x_i ≥ 0` and `∑_{i ∈ F \ S} a^S_ij x_i ≥ r^S_j` for all `(j, S) ∈ U × 2^F`. Since `a^S_ij = 0`
for `i ∈ S`, summing over `i : F` is equivalent to summing over `F \ S`. -/
@[expose] def IsKCPrimalFeasible (I : CIPInstance F U) (x : F → ℝ) : Prop :=
  (∀ i : F, 0 ≤ x i) ∧
    ∀ (j : U) (S : Finset F), I.residualReq S j ≤ ∑ i : F, I.residualContrib S i j * x i

/-- Explicit `F \ S` characterization of `IsKCPrimalFeasible` matching `main.tex:220`. -/
theorem isKCPrimalFeasible_iff_sdiff [DecidableEq F] (I : CIPInstance F U) (x : F → ℝ) :
    I.IsKCPrimalFeasible x ↔
      (∀ i : F, 0 ≤ x i) ∧
        ∀ (j : U) (S : Finset F),
          I.residualReq S j ≤ ∑ i ∈ Finset.univ \ S, I.residualContrib S i j * x i := by
  simp only [IsKCPrimalFeasible, I.sum_sdiff_residualContrib_mul]

/-- The `{0, 1}` indicator of any feasible integer solution is `(KC-LP)` primal-feasible. -/
theorem isKCPrimalFeasible_indicator [DecidableEq F] (I : CIPInstance F U) {X : Finset F}
    (hX : I.IsFeasible X) :
    I.IsKCPrimalFeasible (fun i => if i ∈ X then (1 : ℝ) else 0) := by
  refine ⟨fun i => ?_, fun j S => ?_⟩
  · by_cases hi : i ∈ X <;> simp [hi]
  · have hsum : ∑ i : F, I.residualContrib S i j * (if i ∈ X then (1 : ℝ) else 0) =
        ∑ i ∈ X, I.residualContrib S i j := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hsum]
    exact I.kc_ineq_of_cover (hX j (Finset.mem_univ j)) S

/-- Feasibility of `y : Finset F → U → ℝ` for the knapsack-cover dual program `(KC-DP)`
(`main.tex:224-228`): `y^S_j ≥ 0` and `∑_{j ∈ U} ∑_{S ⊆ F \ {i}} a^S_ij y^S_j ≤ c_i` for every
`i ∈ F`. Since `a^S_ij = 0` for `i ∈ S`, summing over `S : Finset F` is identical. -/
@[expose] def IsKCDualFeasible (I : CIPInstance F U) (y : Finset F → U → ℝ) : Prop :=
  (∀ (S : Finset F) (j : U), 0 ≤ y S j) ∧
    ∀ i : F, ∑ j : U, ∑ S : Finset F, I.residualContrib S i j * y S j ≤ I.cost i

/-- Explicit `S ⊆ F \ {i}` characterization of `IsKCDualFeasible` matching `main.tex:226`. -/
theorem isKCDualFeasible_iff_powerset_erase [DecidableEq F] (I : CIPInstance F U)
    (y : Finset F → U → ℝ) :
    I.IsKCDualFeasible y ↔
      (∀ (S : Finset F) (j : U), 0 ≤ y S j) ∧
        ∀ i : F,
          ∑ j : U, ∑ S ∈ (Finset.univ.erase i).powerset, I.residualContrib S i j * y S j ≤
            I.cost i := by
  simp only [IsKCDualFeasible, I.sum_powerset_erase_residualContrib_mul]

/-- Objective value `∑_{j ∈ U} ∑_{S ⊆ F} r^S_j y^S_j` of `(KC-DP)` (`main.tex:225`). -/
def kcDualObj (I : CIPInstance F U) (y : Finset F → U → ℝ) : ℝ :=
  ∑ j : U, ∑ S : Finset F, I.residualReq S j * y S j

/-- Formula for `kcDualObj`. -/
theorem kcDualObj_eq_sum (I : CIPInstance F U) (y : Finset F → U → ℝ) :
    I.kcDualObj y = ∑ j : U, ∑ S : Finset F, I.residualReq S j * y S j := by
  rfl

/-- **Cost-shares induced by a `(KC-DP)` dual solution `y`** (`eq:cost-shares`, `main.tex:247`):
`ξ_j := ∑_{S ⊆ F} r^S_j y^S_j`. -/
def inducedCostShares (I : CIPInstance F U) (y : Finset F → U → ℝ) (j : U) : ℝ :=
  ∑ S : Finset F, I.residualReq S j * y S j

/-- Expansion of `inducedCostShares`. -/
theorem inducedCostShares_eq_sum (I : CIPInstance F U) (y : Finset F → U → ℝ) (j : U) :
    I.inducedCostShares y j = ∑ S : Finset F, I.residualReq S j * y S j := by
  rfl

/-- Summing `inducedCostShares y` over all users recovers `kcDualObj y` (`main.tex:251`). -/
theorem sum_inducedCostShares_eq_kcDualObj (I : CIPInstance F U) (y : Finset F → U → ℝ) :
    ∑ j : U, I.inducedCostShares y j = I.kcDualObj y := by
  rfl

/-- Dual-feasible solutions induce nonnegative cost-shares. -/
theorem inducedCostShares_nonneg (I : CIPInstance F U) {y : Finset F → U → ℝ}
    (hy : I.IsKCDualFeasible y) (j : U) :
    0 ≤ I.inducedCostShares y j :=
  Finset.sum_nonneg fun S _ => mul_nonneg (I.residualReq_nonneg S j) (hy.1 S j)

/-- **Weak LP duality** between `(KC-LP)` and `(KC-DP)`: for any primal-feasible `x` and
dual-feasible `y`, `kcDualObj y ≤ kcPrimalObj x`. -/
theorem kcDualObj_le_primalObj (I : CIPInstance F U) {x : F → ℝ} {y : Finset F → U → ℝ}
    (hx : I.IsKCPrimalFeasible x) (hy : I.IsKCDualFeasible y) :
    I.kcDualObj y ≤ I.kcPrimalObj x := by
  calc
    I.kcDualObj y = ∑ j : U, ∑ S : Finset F, I.residualReq S j * y S j := by rfl
    _ ≤ ∑ j : U, ∑ S : Finset F,
        (∑ i : F, I.residualContrib S i j * x i) * y S j := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun S _ => ?_
      exact mul_le_mul_of_nonneg_right (hx.2 j S) (hy.1 S j)
    _ = ∑ j : U, ∑ i : F, ∑ S : Finset F, I.residualContrib S i j * y S j * x i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [Finset.sum_mul, mul_right_comm]
      exact Finset.sum_comm
    _ = ∑ i : F, (∑ j : U, ∑ S : Finset F, I.residualContrib S i j * y S j) * x i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.sum_mul]
    _ ≤ ∑ i : F, I.cost i * x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (hy.2 i) (hx.1 i)
    _ = I.kcPrimalObj x := by rfl

/-! ### Sparsity parameters `Δ` and `Γ` (`main.tex:230, 488`) -/

/-- Number of users in `S` to whom facility `i` provides a strictly positive contribution. -/
noncomputable def colCount (I : CIPInstance F U) (S : Finset U) (i : F) : ℕ := by
  classical
  exact (S.filter (fun j => 0 < I.contrib i j)).card

/-- **Coalition column sparsity** `Δ(S) = max_{i ∈ F} |{j ∈ S : a_ij > 0}|` (`main.tex:230, 488`).
-/
noncomputable def colSparsityOn (I : CIPInstance F U) (S : Finset U) : ℕ :=
  Finset.univ.sup (I.colCount S)

/-- **Global column sparsity** `Δ = max_{i ∈ F} |{j ∈ U : a_ij > 0}|` (`main.tex:230`). -/
noncomputable def colSparsity (I : CIPInstance F U) : ℕ :=
  I.colSparsityOn Finset.univ

/-- **Row sparsity** `Γ = max_{j ∈ U} |{i ∈ F : a_ij > 0}|` (`main.tex:230`). -/
noncomputable def rowSparsity (I : CIPInstance F U) : ℕ := by
  classical
  exact Finset.univ.sup fun j : U => (Finset.univ.filter fun i : F => 0 < I.contrib i j).card

/-- Every facility's positive-contribution user count in `S` equals the cardinality of the
filtered subset `{j ∈ S | 0 < a_ij}`. -/
theorem colCount_eq_card_filter (I : CIPInstance F U) (S : Finset U) (i : F)
    [inst : DecidablePred fun j => 0 < I.contrib i j] :
    I.colCount S i = (S.filter fun j => 0 < I.contrib i j).card := by
  classical
  unfold colCount
  congr 1
  ext j
  simp

/-- `colCount S i` never exceeds `S.card`. -/
theorem colCount_le_card (I : CIPInstance F U) (S : Finset U) (i : F) :
    I.colCount S i ≤ S.card := by
  classical
  rw [I.colCount_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- `colSparsityOn S ≤ n` iff every facility serves at most `n` users in `S`. -/
theorem colSparsityOn_le_iff (I : CIPInstance F U) (S : Finset U) (n : ℕ) :
    I.colSparsityOn S ≤ n ↔ ∀ i : F, I.colCount S i ≤ n := by
  simp [colSparsityOn, Finset.sup_le_iff]

/-- `colSparsityOn S` never exceeds `S.card`. -/
theorem colSparsityOn_le_card (I : CIPInstance F U) (S : Finset U) :
    I.colSparsityOn S ≤ S.card :=
  (I.colSparsityOn_le_iff S S.card).2 fun i => I.colCount_le_card S i

/-- Global column sparsity equals `colSparsityOn Finset.univ`. -/
theorem colSparsity_eq (I : CIPInstance F U) :
    I.colSparsity = I.colSparsityOn Finset.univ := by
  rfl

/-- Every facility's positive-contribution user count in `S` is at most `colSparsityOn S`. -/
theorem colCount_le_colSparsityOn (I : CIPInstance F U) (S : Finset U) (i : F) :
    I.colCount S i ≤ I.colSparsityOn S :=
  Finset.le_sup (f := I.colCount S) (Finset.mem_univ i)

/-- `colCount` is monotone in the user coalition `S`. -/
theorem colCount_mono (I : CIPInstance F U) {S T : Finset U} (hST : S ⊆ T) (i : F) :
    I.colCount S i ≤ I.colCount T i := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- Column sparsity `Δ(S)` is monotone in the user coalition `S` (`main.tex:488`). -/
@[gcongr]
theorem colSparsityOn_mono (I : CIPInstance F U) {S T : Finset U} (hST : S ⊆ T) :
    I.colSparsityOn S ≤ I.colSparsityOn T :=
  Finset.sup_le fun i _ => (I.colCount_mono hST i).trans (I.colCount_le_colSparsityOn T i)

/-- `colSparsityOn` on the empty coalition is `0`. -/
@[simp]
theorem colSparsityOn_empty (I : CIPInstance F U) : I.colSparsityOn ∅ = 0 := by
  classical
  simp [colSparsityOn, colCount]

/-- Any nonempty coalition `S` has strictly positive column sparsity `Δ(S) ≥ 1`, because every
user `j ∈ S` has `r_j > 0` and is covered by `F`. -/
theorem colSparsityOn_pos_of_nonempty (I : CIPInstance F U) {S : Finset U} (hS : S.Nonempty) :
    0 < I.colSparsityOn S := by
  classical
  obtain ⟨j, hj⟩ := hS
  have hsum_pos : 0 < ∑ i : F, I.contrib i j := (I.req_pos j).trans_le (I.feasible j)
  have hex : ∃ i : F, 0 < I.contrib i j := by
    by_contra hall
    push Not at hall
    have hle : ∑ i : F, I.contrib i j ≤ 0 :=
      Finset.sum_nonpos fun i _ => hall i
    linarith
  obtain ⟨i, hi_pos⟩ := hex
  have hmem : j ∈ S.filter (fun u => 0 < I.contrib i u) := Finset.mem_filter.2 ⟨hj, hi_pos⟩
  have h1 : 0 < I.colCount S i := Finset.card_pos.2 ⟨j, hmem⟩
  exact h1.trans_le (I.colCount_le_colSparsityOn S i)

/-- Every coalition's column sparsity is at most the global column sparsity `Δ`. -/
theorem colSparsityOn_le_colSparsity (I : CIPInstance F U) (S : Finset U) :
    I.colSparsityOn S ≤ I.colSparsity :=
  I.colSparsityOn_mono (Finset.subset_univ S)

/-- If there is at least one user, global column sparsity is strictly positive. -/
theorem colSparsity_pos [Nonempty U] (I : CIPInstance F U) : 0 < I.colSparsity :=
  I.colSparsityOn_pos_of_nonempty Finset.univ_nonempty

end CIPInstance

end Papers.arxiv_2309_16914
