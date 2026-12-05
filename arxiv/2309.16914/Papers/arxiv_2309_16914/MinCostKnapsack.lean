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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Minimum-Cost Knapsack Primal-Dual Algorithm (Algorithm 2) and Carnes–Shmoys Theorem

Formalizes Algorithm 2 (`alg:primal-dual-ks`, `main.tex:469-483`) and Theorem 3
(`thm:carnes_shmoys`, Carnes and Shmoys 2008, `main.tex:458-464`), together with the exactness
refinement for binary contributions and natural-number requirements (`main.tex:506`), entirely
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2309_16914.CIPInstance.singleUserDualLoad`,
  `Papers.arxiv_2309_16914.CIPInstance.IsSingleUserDualFeasible`,
  `Papers.arxiv_2309_16914.CIPInstance.singleUserDualObj`: single-user `(KC-DP)` dual
  constraints and objective for user `j`.
* `Papers.arxiv_2309_16914.CIPInstance.KnapsackPDReach`: inductive specification of every
  valid execution trace of Algorithm 2 under arbitrary tie-breaking.
* `Papers.arxiv_2309_16914.CIPInstance.minCostKnapsackPD`: deterministic functional
  implementation of Algorithm 2 (`alg:primal-dual-ks`, `main.tex:469-483`).

## Main results

* `Papers.arxiv_2309_16914.CIPInstance.KnapsackPDReach.carnes_shmoys_two_approx`: **Theorem 3**
  (`thm:carnes_shmoys`, `main.tex:458-464`) proved for every valid terminating execution trace of
  Algorithm 2 (independent of tie-breaking).
* `Papers.arxiv_2309_16914.CIPInstance.minCostKnapsackPD_feasible`,
  `Papers.arxiv_2309_16914.CIPInstance.minCostKnapsackPD_dualFeasible`,
  `Papers.arxiv_2309_16914.CIPInstance.minCostKnapsackPD_two_approx`: feasibility,
  single-user `(KC-DP)` dual feasibility, and the factor-`2` approximation guarantee for
  `minCostKnapsackPD`.
* `Papers.arxiv_2309_16914.CIPInstance.minCostKnapsackPD_exact_of_binary_nat`: exactness of
  Algorithm 2 when `a_ij ∈ {0, 1}` and `r_j ∈ ℕ` (`main.tex:506`).
-/

public section

namespace Papers.arxiv_2309_16914

namespace CIPInstance

variable {F U : Type*} [Fintype F] [Fintype U]

/-! ### Single-user `(KC-DP)` constraints and objective -/

/-- Dual load `∑_{S ⊆ F} a^S_ij y_S` placed on facility `i` by a single-user dual vector `y` for
user `j`. Since `a^S_ij = 0` for `i ∈ S`, this equals `∑_{S ⊆ F \ {i}} a^S_ij y_S`. -/
noncomputable def singleUserDualLoad (I : CIPInstance F U) (j : U) (y : Finset F → ℝ) (i : F) :
    ℝ :=
  ∑ S : Finset F, I.residualContrib S i j * y S

/-- Formula for `singleUserDualLoad`. -/
theorem singleUserDualLoad_eq_sum (I : CIPInstance F U) (j : U) (y : Finset F → ℝ) (i : F) :
    I.singleUserDualLoad j y i = ∑ S : Finset F, I.residualContrib S i j * y S := by
  rfl

/-- `singleUserDualLoad` vanishes at the zero dual vector. -/
@[simp]
theorem singleUserDualLoad_zero (I : CIPInstance F U) (j : U) (i : F) :
    I.singleUserDualLoad j 0 i = 0 := by
  simp [singleUserDualLoad]

/-- Single-user `(KC-DP)` dual feasibility for user `j`: `y_S ≥ 0` for all `S ⊆ F` and
`∑_{S ⊆ F \ {i}} a^S_ij y_S ≤ c_i` for every facility `i ∈ F`. -/
@[expose] def IsSingleUserDualFeasible (I : CIPInstance F U) (j : U) (y : Finset F → ℝ) : Prop :=
  (∀ S : Finset F, 0 ≤ y S) ∧ ∀ i : F, I.singleUserDualLoad j y i ≤ I.cost i

/-- Single-user `(KC-DP)` dual objective `∑_{S ⊆ F} r^S_j y_S`. -/
def singleUserDualObj (I : CIPInstance F U) (j : U) (y : Finset F → ℝ) : ℝ :=
  ∑ S : Finset F, I.residualReq S j * y S

/-- Formula for `singleUserDualObj`. -/
theorem singleUserDualObj_eq_sum (I : CIPInstance F U) (j : U) (y : Finset F → ℝ) :
    I.singleUserDualObj j y = ∑ S : Finset F, I.residualReq S j * y S := by
  rfl

/-- Weak duality for the single-user knapsack problem: any single-user dual-feasible `y` has
objective at most the cost of any facility set `X` covering user `j`. -/
theorem singleUserDualObj_le_solCost (I : CIPInstance F U) {j : U} {y : Finset F → ℝ}
    {X : Finset F} (hy : I.IsSingleUserDualFeasible j y)
    (hcover : I.req j ≤ ∑ i ∈ X, I.contrib i j) :
    I.singleUserDualObj j y ≤ I.solCost X := by
  calc
    I.singleUserDualObj j y = ∑ S : Finset F, I.residualReq S j * y S := by rfl
    _ ≤ ∑ S : Finset F, (∑ i ∈ X, I.residualContrib S i j) * y S := by
          refine Finset.sum_le_sum fun S _ => ?_
          exact mul_le_mul_of_nonneg_right (I.kc_ineq_of_cover hcover S) (hy.1 S)
    _ = ∑ i ∈ X, I.singleUserDualLoad j y i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          rfl
    _ ≤ ∑ i ∈ X, I.cost i := Finset.sum_le_sum fun i _ => hy.2 i
    _ = I.solCost X := (I.solCost_eq_sum X).symm

/-! ### Relational specification and invariants of Algorithm 2 (`alg:primal-dual-ks`) -/

/-- Updating `y` at a set `X` where `y X = 0` adds `a^X_ij * δ` to `singleUserDualLoad j y i`. -/
private theorem singleUserDualLoad_update_of_zero [DecidableEq F] (I : CIPInstance F U)
    (j : U) {y : Finset F → ℝ} {X : Finset F} (hyX : y X = 0) (δ : ℝ) (i : F) :
    I.singleUserDualLoad j (Function.update y X δ) i =
      I.singleUserDualLoad j y i + I.residualContrib X i j * δ := by
  rw [I.singleUserDualLoad_eq_sum, I.singleUserDualLoad_eq_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ X),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ X)]
  have hrest :
      ∑ S ∈ Finset.univ.erase X, I.residualContrib S i j * Function.update y X δ S =
        ∑ S ∈ Finset.univ.erase X, I.residualContrib S i j * y S := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hS)]
  rw [hrest, Function.update_self, hyX, mul_zero, zero_add, add_comm]

/-- Reachable state `(X, y)` of Algorithm 2 (`alg:primal-dual-ks`, `main.tex:469-483`) under any
valid tie-breaking choice of tight facility `iStar`. -/
inductive KnapsackPDReach [DecidableEq F] (I : CIPInstance F U) (j : U) :
    Finset F → (Finset F → ℝ) → Prop
  /-- Initial state `X = ∅`, `y = 0` (`main.tex:473`). -/
  | base : KnapsackPDReach I j ∅ 0
  /-- One while-loop iteration (`main.tex:474-480`): while `r^X_j > 0`, increase `y^X_j` by `δ ≥ 0`
  until some facility `iStar ∉ X` with `a^X_{iStar, j} > 0` becomes tight while keeping all
  single-user dual constraints feasible, then add `iStar` to `X`. -/
  | step {X : Finset F} {y : Finset F → ℝ} {iStar : F} {δ : ℝ}
      (hprev : KnapsackPDReach I j X y)
      (hres : 0 < I.residualReq X j)
      (hiStar_notMem : iStar ∉ X)
      (hiStar_pos : 0 < I.residualContrib X iStar j)
      (hδ_nonneg : 0 ≤ δ)
      (hfeas : ∀ i : F, I.singleUserDualLoad j y i + I.residualContrib X i j * δ ≤ I.cost i)
      (htight : I.singleUserDualLoad j y iStar + I.residualContrib X iStar j * δ = I.cost iStar) :
      KnapsackPDReach I j (insert iStar X) (Function.update y X δ)

namespace KnapsackPDReach

/-- Loop invariants maintained at every reachable state `(X, y)` of Algorithm 2:
1. `y` is single-user `(KC-DP)` dual-feasible;
2. every set `S` in the support of `y` is a strict subset of `X`;
3. every facility `i ∈ X` has a tight dual constraint. -/
theorem invariants [DecidableEq F] {I : CIPInstance F U} {j : U} {X : Finset F}
    {y : Finset F → ℝ} (h : I.KnapsackPDReach j X y) :
    I.IsSingleUserDualFeasible j y ∧
      (∀ S : Finset F, y S ≠ 0 → S ⊂ X) ∧
      (∀ i ∈ X, I.singleUserDualLoad j y i = I.cost i) := by
  induction h with
  | base =>
    refine ⟨⟨fun _ => le_rfl, fun i => by simp [I.cost_nonneg i]⟩,
      fun _ hne => False.elim (hne rfl), fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @step X y iStar δ _ _ hiStar_notMem _ hδ_nonneg hfeas htight ih =>
    obtain ⟨⟨hy_nn, _⟩, hsupp, ht_prev⟩ := ih
    have hyX : y X = 0 := by
      by_contra hne
      exact (hsupp X hne).ne rfl
    have hload : ∀ i : F, I.singleUserDualLoad j (Function.update y X δ) i =
        I.singleUserDualLoad j y i + I.residualContrib X i j * δ :=
      I.singleUserDualLoad_update_of_zero j hyX δ
    refine ⟨⟨fun S => ?_, fun i => by rw [hload i]; exact hfeas i⟩, fun S hS => ?_, fun i hi => ?_⟩
    · by_cases hSX : S = X
      · subst hSX; simpa using hδ_nonneg
      · rw [Function.update_of_ne hSX]; exact hy_nn S
    · by_cases hSX : S = X
      · subst hSX
        exact Finset.ssubset_insert hiStar_notMem
      · rw [Function.update_of_ne hSX] at hS
        exact (hsupp S hS).trans (Finset.ssubset_insert hiStar_notMem)
    · rw [hload i]
      rcases Finset.mem_insert.1 hi with rfl | hiX
      · exact htight
      · rw [I.residualContrib_of_mem hiX, zero_mul, add_zero]
        exact ht_prev i hiX

/-- Every reachable state of Algorithm 2 maintains single-user `(KC-DP)` dual feasibility. -/
theorem isSingleUserDualFeasible [DecidableEq F] {I : CIPInstance F U} {j : U} {X : Finset F}
    {y : Finset F → ℝ} (h : I.KnapsackPDReach j X y) :
    I.IsSingleUserDualFeasible j y :=
  h.invariants.1

/-- Decomposition of the cost of `X` at any reachable state via tightness of all `i ∈ X`. -/
private theorem solCost_eq_sum_y_mul_sum_residualContrib [DecidableEq F] {I : CIPInstance F U}
    {j : U} {X : Finset F} {y : Finset F → ℝ} (h : I.KnapsackPDReach j X y) :
    I.solCost X = ∑ S : Finset F, y S * ∑ i ∈ X, I.residualContrib S i j := by
  have htight := h.invariants.2.2
  calc
    I.solCost X = ∑ i ∈ X, I.cost i := I.solCost_eq_sum X
    _ = ∑ i ∈ X, I.singleUserDualLoad j y i :=
        Finset.sum_congr rfl fun i hi => (htight i hi).symm
    _ = ∑ i ∈ X, ∑ S : Finset F, I.residualContrib S i j * y S := rfl
    _ = ∑ S : Finset F, ∑ i ∈ X, I.residualContrib S i j * y S := Finset.sum_comm
    _ = ∑ S : Finset F, y S * ∑ i ∈ X, I.residualContrib S i j := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Theorem 3 (`thm:carnes_shmoys`, Carnes and Shmoys 2008, `main.tex:458-464`)**: for every
terminating execution trace `(X, y)` of Algorithm 2 (regardless of tie-breaking), `X` covers user
`j`, `y` is single-user `(KC-DP)` dual-feasible, and `∑_{i ∈ X} c_i ≤ 2 ∑_{S ⊆ F} r^S_j y^S_j`. -/
theorem carnes_shmoys_two_approx [DecidableEq F] {I : CIPInstance F U} {j : U} {X : Finset F}
    {y : Finset F → ℝ} (h : I.KnapsackPDReach j X y) (hterm : I.residualReq X j = 0) :
    I.req j ≤ ∑ i ∈ X, I.contrib i j ∧
      I.IsSingleUserDualFeasible j y ∧
      I.solCost X ≤ 2 * I.singleUserDualObj j y := by
  have hcover : I.req j ≤ ∑ i ∈ X, I.contrib i j := (I.residualReq_eq_zero_iff X j).1 hterm
  refine ⟨hcover, h.isSingleUserDualFeasible, ?_⟩
  cases h with
  | base =>
    exfalso
    rw [I.residualReq_empty] at hterm
    exact (I.req_pos j).ne' hterm
  | @step X₀ y₀ iStar δ hprev hres hiStar_notMem hiStar_pos hδ_nonneg hfeas htight =>
    have hstep : I.KnapsackPDReach j (insert iStar X₀) (Function.update y₀ X₀ δ) :=
      .step hprev hres hiStar_notMem hiStar_pos hδ_nonneg hfeas htight
    obtain ⟨_, hsupp₀, _⟩ := hprev.invariants
    have hX₀_lt : ∑ i ∈ X₀, I.contrib i j < I.req j := (I.residualReq_pos_iff X₀ j).1 hres
    have hy_nn := hstep.isSingleUserDualFeasible.1
    rw [hstep.solCost_eq_sum_y_mul_sum_residualContrib, I.singleUserDualObj_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hyS : Function.update y₀ X₀ δ S = 0
    · simp [hyS]
    · have hS_sub : S ⊆ X₀ := by
        by_cases hSX₀ : S = X₀
        · subst hSX₀; exact Finset.Subset.refl _
        · rw [Function.update_of_ne hSX₀] at hyS
          exact (hsupp₀ S hyS).le
      have hpart1 : I.residualContrib S iStar j ≤ I.residualReq S j :=
        I.residualContrib_le_residualReq S iStar j
      have hpart2 : ∑ i ∈ X₀, I.residualContrib S i j ≤ I.residualReq S j := by
        rw [← I.sum_sdiff_residualContrib X₀ S j]
        calc
          ∑ i ∈ X₀ \ S, I.residualContrib S i j
              ≤ ∑ i ∈ X₀ \ S, I.contrib i j :=
                Finset.sum_le_sum fun i _ => I.residualContrib_le_contrib S i j
          _ = ∑ i ∈ X₀, I.contrib i j - ∑ i ∈ S, I.contrib i j := by
                have hsplit := Finset.sum_sdiff hS_sub (f := fun i => I.contrib i j)
                linarith
          _ ≤ I.req j - ∑ i ∈ S, I.contrib i j := by linarith
          _ ≤ I.residualReq S j := by rw [I.residualReq_eq]; exact le_max_left _ _
      have hsum_le : ∑ i ∈ insert iStar X₀, I.residualContrib S i j ≤ 2 * I.residualReq S j := by
        rw [Finset.sum_insert hiStar_notMem]
        linarith
      calc
        Function.update y₀ X₀ δ S * ∑ i ∈ insert iStar X₀, I.residualContrib S i j
            ≤ Function.update y₀ X₀ δ S * (2 * I.residualReq S j) :=
              mul_le_mul_of_nonneg_left hsum_le (hy_nn S)
        _ = 2 * (I.residualReq S j * Function.update y₀ X₀ δ S) := by ring

/-- **Binary-contribution exactness (`main.tex:506`)**: if every facility contribution for user
`j` is binary (`0` or `1`) and `r_j` is a natural number `k : ℕ`, then any terminating trace of
Algorithm 2 is exact: `c(X) = ∑_{S ⊆ F} r^S_j y^S_j = minCost {j}`. -/
theorem exact_of_binary_nat [DecidableEq F] {I : CIPInstance F U} {j : U} {X : Finset F}
    {y : Finset F → ℝ} (h : I.KnapsackPDReach j X y) (hterm : I.residualReq X j = 0)
    (ha : ∀ i : F, I.contrib i j = 0 ∨ I.contrib i j = 1) {k : ℕ} (hr : I.req j = (k : ℝ)) :
    I.solCost X = I.singleUserDualObj j y ∧ I.solCost X = I.minCost {j} := by
  have hcover : I.req j ≤ ∑ i ∈ X, I.contrib i j := (I.residualReq_eq_zero_iff X j).1 hterm
  have hdual_le : I.singleUserDualObj j y ≤ I.solCost X :=
    I.singleUserDualObj_le_solCost h.isSingleUserDualFeasible hcover
  have hle : I.solCost X ≤ I.singleUserDualObj j y := by
    cases h with
    | base =>
      exfalso
      rw [I.residualReq_empty] at hterm
      exact (I.req_pos j).ne' hterm
    | @step X₀ y₀ iStar δ hprev hres hiStar_notMem hiStar_pos hδ_nonneg hfeas htight =>
      classical
      have hstep : I.KnapsackPDReach j (insert iStar X₀) (Function.update y₀ X₀ δ) :=
        .step hprev hres hiStar_notMem hiStar_pos hδ_nonneg hfeas htight
      obtain ⟨_, hsupp₀, _⟩ := hprev.invariants
      have hX₀_lt : ∑ i ∈ X₀, I.contrib i j < (k : ℝ) := by
        rw [← hr]
        exact (I.residualReq_pos_iff X₀ j).1 hres
      -- Express `∑ i ∈ X₀, contrib i j` as the cardinality of `{i ∈ X₀ | contrib i j = 1}`.
      let ones : Finset F := X₀.filter (fun i => I.contrib i j = 1)
      have hX₀_nat : ∑ i ∈ X₀, I.contrib i j = (ones.card : ℝ) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun i => I.contrib i j = 1) X₀)]
        · calc
            ∑ i ∈ ones, I.contrib i j = ∑ _i ∈ ones, (1 : ℝ) :=
              Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2
            _ = (ones.card : ℝ) := by simp
        · intro i hiX₀ hiNot
          simp only [Finset.mem_filter, hiX₀, true_and] at hiNot
          exact (ha i).resolve_right hiNot
      have hcard_lt : ones.card < k := by
        exact_mod_cast (hX₀_nat ▸ hX₀_lt)
      have hX₀_le_sub : ∑ i ∈ X₀, I.contrib i j ≤ I.req j - 1 := by
        rw [hX₀_nat, hr]
        have hnat : ones.card + 1 ≤ k := hcard_lt
        have hreal : (ones.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
        linarith
      have hiStar_le_one : I.contrib iStar j ≤ 1 := by
        rcases ha iStar with h0 | h1 <;> linarith
      have hy_nn := hstep.isSingleUserDualFeasible.1
      rw [hstep.solCost_eq_sum_y_mul_sum_residualContrib, I.singleUserDualObj_eq_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hyS : Function.update y₀ X₀ δ S = 0
      · simp [hyS]
      · have hS_sub : S ⊆ X₀ := by
          by_cases hSX₀ : S = X₀
          · subst hSX₀; exact Finset.Subset.refl _
          · rw [Function.update_of_ne hSX₀] at hyS
            exact (hsupp₀ S hyS).le
        have hsum_le : ∑ i ∈ insert iStar X₀, I.residualContrib S i j ≤ I.residualReq S j := by
          rw [Finset.sum_insert hiStar_notMem, ← I.sum_sdiff_residualContrib X₀ S j]
          have h1 : I.residualContrib S iStar j ≤ 1 :=
            (I.residualContrib_le_contrib S iStar j).trans hiStar_le_one
          have h2 : ∑ i ∈ X₀ \ S, I.residualContrib S i j ≤
              ∑ i ∈ X₀, I.contrib i j - ∑ i ∈ S, I.contrib i j := by
            calc
              ∑ i ∈ X₀ \ S, I.residualContrib S i j
                  ≤ ∑ i ∈ X₀ \ S, I.contrib i j :=
                    Finset.sum_le_sum fun i _ => I.residualContrib_le_contrib S i j
              _ = ∑ i ∈ X₀, I.contrib i j - ∑ i ∈ S, I.contrib i j := by
                    have hsplit := Finset.sum_sdiff hS_sub (f := fun i => I.contrib i j)
                    linarith
          have h3 : I.req j - ∑ i ∈ S, I.contrib i j ≤ I.residualReq S j := by
            rw [I.residualReq_eq]; exact le_max_left _ _
          linarith
        calc
          Function.update y₀ X₀ δ S * ∑ i ∈ insert iStar X₀, I.residualContrib S i j
              ≤ Function.update y₀ X₀ δ S * I.residualReq S j :=
                mul_le_mul_of_nonneg_left hsum_le (hy_nn S)
          _ = I.residualReq S j * Function.update y₀ X₀ δ S := mul_comm _ _
  have heq : I.solCost X = I.singleUserDualObj j y := le_antisymm hle hdual_le
  refine ⟨heq, le_antisymm ?_ (I.minCost_le fun u hu => by
    rw [Finset.mem_singleton.1 hu]; exact hcover)⟩
  obtain ⟨Xopt, hXopt, hcost⟩ := I.exists_optSolFor {j}
  rw [← hcost, heq]
  exact I.singleUserDualObj_le_solCost h.isSingleUserDualFeasible
    (hXopt j (Finset.mem_singleton_self j))

end KnapsackPDReach

/-! ### Deterministic implementation of Algorithm 2 (`alg:primal-dual-ks`) -/

/-- Whenever `r^X_j > 0`, there exists a facility `i ∉ X` with `a^X_ij > 0`. -/
private theorem exists_avail_of_residualReq_pos (I : CIPInstance F U) {X : Finset F} {j : U}
    (hres : 0 < I.residualReq X j) :
    ∃ i : F, i ∉ X ∧ 0 < I.residualContrib X i j := by
  classical
  have hlt : ∑ i ∈ X, I.contrib i j < I.req j := (I.residualReq_pos_iff X j).1 hres
  have hfeas := I.feasible j
  have hsplit : ∑ i ∈ Finset.univ \ X, I.contrib i j + ∑ i ∈ X, I.contrib i j =
      ∑ i : F, I.contrib i j := Finset.sum_sdiff (Finset.subset_univ X)
  have hpos_sum : 0 < ∑ i ∈ Finset.univ \ X, I.contrib i j := by linarith
  have hex : ∃ i ∈ Finset.univ \ X, 0 < I.contrib i j := by
    by_contra hall
    push Not at hall
    have hle : ∑ i ∈ Finset.univ \ X, I.contrib i j ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨i, hi_mem, hi_pos⟩ := hex
  have hi_notMem : i ∉ X := (Finset.mem_sdiff.1 hi_mem).2
  exact ⟨i, hi_notMem, I.residualContrib_pos_of_notMem hi_notMem hi_pos hres⟩

/-- Candidate facilities `i ∉ X` with strictly positive residual contribution `a^X_ij > 0`. -/
private noncomputable def pdAvail [DecidableEq F] (I : CIPInstance F U) (j : U)
    (X : Finset F) : Finset F :=
  Finset.univ.filter fun i => i ∉ X ∧ 0 < I.residualContrib X i j

private theorem pdAvail_nonempty [DecidableEq F] (I : CIPInstance F U) {X : Finset F} {j : U}
    (hres : 0 < I.residualReq X j) : (I.pdAvail j X).Nonempty := by
  obtain ⟨i, hi_not, hi_pos⟩ := I.exists_avail_of_residualReq_pos hres
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_not, hi_pos⟩⟩

/-- Ratio `(c_i - load_i) / a^X_ij` determining the dual step size at state `(X, y)`. -/
private noncomputable def pdRatio (I : CIPInstance F U) (j : U) (X : Finset F)
    (y : Finset F → ℝ) (i : F) : ℝ :=
  (I.cost i - I.singleUserDualLoad j y i) / I.residualContrib X i j

/-- One deterministic primal-dual step from state `(X, y)` when `r^X_j > 0`, returning
`(iStar, δ)` with `iStar ∈ pdAvail j X` minimizing `pdRatio`. -/
private noncomputable def pdStepChoice [DecidableEq F] (I : CIPInstance F U) (j : U)
    (X : Finset F) (y : Finset F → ℝ) (hres : 0 < I.residualReq X j) :
    { p : F × ℝ //
      p.1 ∉ X ∧ 0 < I.residualContrib X p.1 j ∧
      (I.IsSingleUserDualFeasible j y → 0 ≤ p.2) ∧
      (I.IsSingleUserDualFeasible j y →
        ∀ i : F, I.singleUserDualLoad j y i + I.residualContrib X i j * p.2 ≤ I.cost i) ∧
      I.singleUserDualLoad j y p.1 + I.residualContrib X p.1 j * p.2 = I.cost p.1 } := by
  have hne := I.pdAvail_nonempty hres
  let δ : ℝ := (I.pdAvail j X).inf' hne (I.pdRatio j X y)
  have hex : ∃ i ∈ I.pdAvail j X, δ = I.pdRatio j X y i :=
    Finset.exists_mem_eq_inf' hne (I.pdRatio j X y)
  let iStar : F := Classical.choose hex
  have hiStar_spec := Classical.choose_spec hex
  have hiStar_avail : iStar ∈ I.pdAvail j X := hiStar_spec.1
  have hiStar_eq : I.pdRatio j X y iStar = δ := hiStar_spec.2.symm
  have hiStar_notMem : iStar ∉ X := (Finset.mem_filter.1 hiStar_avail).2.1
  have hiStar_pos : 0 < I.residualContrib X iStar j := (Finset.mem_filter.1 hiStar_avail).2.2
  refine ⟨(iStar, δ), hiStar_notMem, hiStar_pos, ?_, ?_, ?_⟩
  · intro hy
    rw [← hiStar_eq, pdRatio]
    exact div_nonneg (sub_nonneg.2 (hy.2 iStar)) hiStar_pos.le
  · intro hy i
    by_cases hi_avail : i ∈ I.pdAvail j X
    · have hi_pos : 0 < I.residualContrib X i j := (Finset.mem_filter.1 hi_avail).2.2
      have hδ_le : δ ≤ I.pdRatio j X y i := Finset.inf'_le (I.pdRatio j X y) hi_avail
      have hmul : I.residualContrib X i j * δ ≤ I.cost i - I.singleUserDualLoad j y i := by
        rw [pdRatio, le_div_iff₀ hi_pos, mul_comm] at hδ_le
        exact hδ_le
      linarith
    · have ha0 : I.residualContrib X i j = 0 := by
        by_contra hne0
        have hpos : 0 < I.residualContrib X i j :=
          lt_of_le_of_ne (I.residualContrib_nonneg X i j) (Ne.symm hne0)
        have hi_notMem : i ∉ X := by
          intro hiX
          exact hne0 (I.residualContrib_of_mem hiX j)
        exact hi_avail (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_notMem, hpos⟩)
      rw [ha0, zero_mul, add_zero]
      exact hy.2 i
  · have hmul :
        I.residualContrib X iStar j * δ = I.cost iStar - I.singleUserDualLoad j y iStar := by
      rw [← hiStar_eq, pdRatio]
      field_simp [hiStar_pos.ne']
    linarith

/-- Well-founded while loop implementing Algorithm 2 (`alg:primal-dual-ks`, `main.tex:474-480`),
terminating on the strictly decreasing measure `(Finset.univ \ X).card`. -/
private noncomputable def pdLoop [DecidableEq F] (I : CIPInstance F U) (j : U)
    (X : Finset F) (y : Finset F → ℝ) : Finset F × (Finset F → ℝ) :=
  if hres : 0 < I.residualReq X j then
    let step := I.pdStepChoice j X y hres
    let X' := insert step.1.1 X
    let y' := Function.update y X step.1.2
    have hcard : (Finset.univ \ X').card < (Finset.univ \ X).card := by
      have hmem : step.1.1 ∈ Finset.univ \ X :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, step.2.1⟩
      have hnot : step.1.1 ∉ Finset.univ \ X' := by
        simp [X']
      have hsub : Finset.univ \ X' ⊆ Finset.univ \ X :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsub, fun heq => hnot (heq ▸ hmem)⟩)
    pdLoop I j X' y'
  else
    (X, y)
termination_by (Finset.univ \ X).card

private theorem pdLoop_spec [DecidableEq F] (I : CIPInstance F U) (j : U)
    (X : Finset F) (y : Finset F → ℝ) (hreach : I.KnapsackPDReach j X y) :
    let res := I.pdLoop j X y
    I.KnapsackPDReach j res.1 res.2 ∧ I.residualReq res.1 j = 0 := by
  unfold pdLoop
  split_ifs with hres
  · let step := I.pdStepChoice j X y hres
    have hy : I.IsSingleUserDualFeasible j y := hreach.isSingleUserDualFeasible
    have hnext : I.KnapsackPDReach j (insert step.1.1 X) (Function.update y X step.1.2) :=
      .step hreach hres step.2.1 step.2.2.1 (step.2.2.2.1 hy) (step.2.2.2.2.1 hy) step.2.2.2.2.2
    have hcard : (Finset.univ \ insert step.1.1 X).card < (Finset.univ \ X).card := by
      have hmem : step.1.1 ∈ Finset.univ \ X :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ _, step.2.1⟩
      have hnot : step.1.1 ∉ Finset.univ \ insert step.1.1 X := by simp
      have hsub : Finset.univ \ insert step.1.1 X ⊆ Finset.univ \ X :=
        Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _)
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsub, fun heq => hnot (heq ▸ hmem)⟩)
    exact pdLoop_spec I j (insert step.1.1 X) (Function.update y X step.1.2) hnext
  · exact ⟨hreach, le_antisymm (not_lt.1 hres) (I.residualReq_nonneg X j)⟩
termination_by (Finset.univ \ X).card

/-- **Algorithm 2 (`alg:primal-dual-ks`, `main.tex:469-483`)**: Minimum-Cost Knapsack
Primal-Dual Algorithm for a single user `j ∈ U`, returning a facility selection `X_j ⊆ F` and a
single-user `(KC-DP)` dual solution `y_j : Finset F → ℝ`. -/
noncomputable def minCostKnapsackPD (I : CIPInstance F U) (j : U) :
    Finset F × (Finset F → ℝ) :=
  @pdLoop F U _ _ (Classical.decEq F) I j ∅ 0

/-- `minCostKnapsackPD` returns a terminating reachable state of `KnapsackPDReach`. -/
theorem minCostKnapsackPD_reach [inst : DecidableEq F] (I : CIPInstance F U) (j : U) :
    I.KnapsackPDReach j (I.minCostKnapsackPD j).1 (I.minCostKnapsackPD j).2 ∧
      I.residualReq (I.minCostKnapsackPD j).1 j = 0 := by
  have hdec : Classical.decEq F = inst := Subsingleton.elim _ _
  have heq : I.minCostKnapsackPD j = @pdLoop F U _ _ inst I j ∅ 0 := by
    unfold minCostKnapsackPD
    rw [hdec]
  rw [heq]
  exact I.pdLoop_spec j ∅ 0 .base

/-- The facility selection returned by Algorithm 2 covers user `j`. -/
theorem minCostKnapsackPD_feasible (I : CIPInstance F U) (j : U) :
    I.req j ≤ ∑ i ∈ (I.minCostKnapsackPD j).1, I.contrib i j := by
  classical
  obtain ⟨hreach, hterm⟩ := I.minCostKnapsackPD_reach j
  exact (hreach.carnes_shmoys_two_approx hterm).1

/-- The dual solution returned by Algorithm 2 is single-user `(KC-DP)` dual-feasible. -/
theorem minCostKnapsackPD_dualFeasible (I : CIPInstance F U) (j : U) :
    I.IsSingleUserDualFeasible j (I.minCostKnapsackPD j).2 := by
  classical
  obtain ⟨hreach, hterm⟩ := I.minCostKnapsackPD_reach j
  exact (hreach.carnes_shmoys_two_approx hterm).2.1

/-- **Theorem 3 (`thm:carnes_shmoys`, Carnes and Shmoys 2008, `main.tex:458-464`)** for
`minCostKnapsackPD`: `∑_{i ∈ X_j} c_i ≤ 2 ∑_{S ⊆ F} r^S_j y^S_j`. -/
theorem minCostKnapsackPD_two_approx (I : CIPInstance F U) (j : U) :
    I.solCost (I.minCostKnapsackPD j).1 ≤ 2 * I.singleUserDualObj j (I.minCostKnapsackPD j).2 := by
  classical
  obtain ⟨hreach, hterm⟩ := I.minCostKnapsackPD_reach j
  exact (hreach.carnes_shmoys_two_approx hterm).2.2

/-- **Binary-contribution exactness (`main.tex:506`)** for `minCostKnapsackPD`: if
`a_ij ∈ {0, 1}` for all `i` and `r_j = k` for some `k : ℕ`, then `minCostKnapsackPD` returns an
exact optimal solution with zero duality gap (`c(X_j) = ∑_S r^S_j y^S_j = minCost {j}`). -/
theorem minCostKnapsackPD_exact_of_binary_nat (I : CIPInstance F U) (j : U)
    (ha : ∀ i : F, I.contrib i j = 0 ∨ I.contrib i j = 1) {k : ℕ} (hr : I.req j = (k : ℝ)) :
    I.solCost (I.minCostKnapsackPD j).1 = I.singleUserDualObj j (I.minCostKnapsackPD j).2 ∧
      I.solCost (I.minCostKnapsackPD j).1 = I.minCost {j} := by
  classical
  obtain ⟨hreach, hterm⟩ := I.minCostKnapsackPD_reach j
  exact hreach.exact_of_binary_nat hterm ha hr

end CIPInstance

end Papers.arxiv_2309_16914
