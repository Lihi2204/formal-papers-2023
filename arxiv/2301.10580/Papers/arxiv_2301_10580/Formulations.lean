module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Justo Puerto, Antonio M.
   Rodríguez-Chía, Francisco Temprano, "A Mathematical Programming approach to Overlapping
   community detection by cluster's Shapley value", arXiv:2301.10580,
   https://arxiv.org/abs/2301.10580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10580.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MILP Formulations for Overlapping Community Detection via Cluster Shapley Value

This module formalizes the mixed-integer linear programming (MILP) formulations `F_{Sh-JK}` and
`F_{Sh-Mod}^*` (and `F_{Sh-Mod}'` via its weight parameter), proving exactness of the binary
linearizations, integrality of continuous relaxations, equivalence between linear stability
constraints and cooperative-game coalition stability, elimination of mutual inclusion via
non-inclusion and symmetry-breaking constraints, objective function identities, and joint
non-vacuity on concrete overlapping community instances.

## Main declarations

- `Papers.arxiv_2301_10580.isBinary`, `Papers.arxiv_2301_10580.z_linearization_iff`,
  `Papers.arxiv_2301_10580.h_linearization_iff`,
  `Papers.arxiv_2301_10580.y_linearization_iff`:
  exactness and continuous-relaxation integrality of the `z`, `h`, and `y` linearizations.
- `Papers.arxiv_2301_10580.coalitionOf`,
  `Papers.arxiv_2301_10580.quadStability_iff_isStableCoalition`,
  `Papers.arxiv_2301_10580.linearStabilityJK_iff_isStableCoalition`,
  `Papers.arxiv_2301_10580.linearStabilityMod_iff_isStableCoalition`,
  `Papers.arxiv_2301_10580.linearStabilityJK_not_equiv_of_neg`:
  exact equivalences between quadratic/linear MILP stability constraints and coalition stability,
  together with a 2-vertex counterexample showing why nonnegative weights are required for the
  Jonnalagadda--Kuppusamy linearization.
- `Papers.arxiv_2301_10580.nonInclusion_iff`,
  `Papers.arxiv_2301_10580.no_mutual_inclusion_of_nonInclusion_and_order`:
  elimination of mutual community inclusion from non-inclusion and cardinality-ordering constraints.
- `Papers.arxiv_2301_10580.IsFeasibleShJK`, `Papers.arxiv_2301_10580.objShJK`,
  `Papers.arxiv_2301_10580.IsFeasibleShMod`, `Papers.arxiv_2301_10580.objShMod`,
  `Papers.arxiv_2301_10580.coverObjective`,
  `Papers.arxiv_2301_10580.objShJK_eq_sum_wgcCharFun`,
  `Papers.arxiv_2301_10580.objShJK_eq_sum_wgcShapleyPayoff`,
  `Papers.arxiv_2301_10580.objShMod_eq_coverObjective`,
  `Papers.arxiv_2301_10580.coverObjective_erase_subset`:
  MILP feasible sets, objective equivalences, and subset-erasure invariance.
- `Papers.arxiv_2301_10580.exists_feasibleShJK_example`,
  `Papers.arxiv_2301_10580.exists_feasibleShMod_example`:
  concrete non-degenerate 4-vertex overlapping-community witnesses for both formulations.

## Source correspondence

Corresponds to Section 2 (`templateArxiv.tex`, Equations (5)–(10) and (12)–(19)), Subsection 2.2
(Equations (36)–(41)), and the cover objective identity `f^*(\Pi)` in Section 3 of
`arXiv:2301.10580`.
-/

namespace Papers.arxiv_2301_10580

open scoped BigOperators

public section

noncomputable section

/-! ### Binary Linearizations and Continuous-Relaxation Integrality -/

/-- A real decision variable takes binary values in `{0, 1}`. -/
def isBinary (x : ℝ) : Prop :=
  x = 0 ∨ x = 1

@[simp]
theorem isBinary_iff (x : ℝ) : isBinary x ↔ x = 0 ∨ x = 1 :=
  Iff.rfl

/-- Exact linearization of `z = x * y` for binary `x, y ∈ {0, 1}` and continuous `z ∈ [0, 1]`
(constraints `\label{cons:jonnalagadda3}`--`\label{cons:jonnalagadda5}` and
`\label{cons:jonnalagadda7}`). -/
theorem z_linearization_iff {x y z : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (z ≤ x ∧ z ≤ y ∧ x + y - z ≤ 1) ↔ z = x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> constructor <;> intro h
  · linarith
  · simp [h]
  · linarith
  · simp [h]
  · linarith
  · simp [h]
  · linarith
  · simp [h]

/-- Any `z ∈ [0, 1]` satisfying the `z`-linearization constraints for binary `x, y` is automatically
binary. -/
theorem z_isBinary_of_linearization {x y z : ℝ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hlin : z ≤ x ∧ z ≤ y ∧ x + y - z ≤ 1) :
    isBinary z := by
  rw [isBinary_iff, (z_linearization_iff hx hy hz0 hz1).mp hlin]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Exact linearization of `h = x_r (1 - x_k)` for binary `x_k, x_r ∈ {0, 1}` and continuous
`h ∈ [0, 1]` (constraints `\label{shapley10}`--`\label{shapley12}` and `\label{inclusion5}`). -/
theorem h_linearization_iff {xk xr h : ℝ} (hx : xk = 0 ∨ xk = 1) (hr : xr = 0 ∨ xr = 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    (h ≤ 1 - xk ∧ h ≤ xr ∧ xr - xk - h ≤ 0) ↔ h = xr * (1 - xk) := by
  rcases hx with rfl | rfl <;> rcases hr with rfl | rfl <;> constructor <;> intro h'
  · linarith
  · simp [h']
  · linarith
  · simp [h']
  · linarith
  · simp [h']
  · linarith
  · simp [h']

/-- Any `h ∈ [0, 1]` satisfying the `h`-linearization constraints for binary `x_k, x_r` is
automatically binary. -/
theorem h_isBinary_of_linearization {xk xr h : ℝ} (hx : xk = 0 ∨ xk = 1) (hr : xr = 0 ∨ xr = 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hlin : h ≤ 1 - xk ∧ h ≤ xr ∧ xr - xk - h ≤ 0) :
    isBinary h := by
  rw [isBinary_iff, (h_linearization_iff hx hr hh0 hh1).mp hlin]
  rcases hx with rfl | rfl <;> rcases hr with rfl | rfl <;> simp

/-- Exact linearization of the common-community indicator `y_{ij}` for binary `x` and continuous
`y_{ij} ∈ [0, 1]` (constraints `\label{shapley2}`--`\label{shapley4}`). -/
theorem y_linearization_iff {V : Type*} {nc : ℕ} {x : V → Fin nc → ℝ} {i j : V} {yval : ℝ}
    [Decidable (∃ k : Fin nc, x i k = 1 ∧ x j k = 1)]
    (hx : ∀ k : Fin nc, x i k = 0 ∨ x i k = 1)
    (hy : ∀ k : Fin nc, x j k = 0 ∨ x j k = 1)
    (hy0 : 0 ≤ yval) (hy1 : yval ≤ 1) :
    ((∀ k : Fin nc, x i k + x j k - 1 ≤ yval) ∧ yval ≤ ∑ k : Fin nc, x i k * x j k) ↔
      yval = if ∃ k : Fin nc, x i k = 1 ∧ x j k = 1 then 1 else 0 := by
  by_cases hex : ∃ k : Fin nc, x i k = 1 ∧ x j k = 1
  · simp only [hex, ↓reduceIte]
    constructor
    · rintro ⟨hle, -⟩
      rcases hex with ⟨k, hxk, hyk⟩
      have hk := hle k
      linarith
    · rintro rfl
      refine ⟨fun k ↦ ?_, ?_⟩
      · rcases hx k with h0 | h1 <;> rcases hy k with h0' | h1' <;> linarith
      · rcases hex with ⟨k₀, hxk₀, hyk₀⟩
        have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin nc)), 0 ≤ x i k * x j k := by
          intro k _
          rcases hx k with h | h <;> rcases hy k with h' | h' <;> simp [h, h']
        have hsingle : x i k₀ * x j k₀ ≤ ∑ k : Fin nc, x i k * x j k :=
          Finset.single_le_sum hnonneg (Finset.mem_univ k₀)
        linarith [show x i k₀ * x j k₀ = 1 by simp [hxk₀, hyk₀]]
  · simp only [hex, ↓reduceIte]
    have hprod0 : ∀ k : Fin nc, x i k * x j k = 0 := by
      intro k
      rcases hx k with h0 | h1
      · simp [h0]
      · rcases hy k with h0' | h1'
        · simp [h0']
        · exact False.elim (hex ⟨k, h1, h1'⟩)
    have hsum0 : ∑ k : Fin nc, x i k * x j k = 0 := by
      simp [hprod0]
    constructor
    · rintro ⟨-, hle⟩
      linarith
    · rintro rfl
      refine ⟨fun k ↦ ?_, by linarith⟩
      rcases hx k with h0 | h1 <;> rcases hy k with h0' | h1'
      · linarith
      · linarith
      · linarith
      · exact False.elim (hex ⟨k, h1, h1'⟩)

/-- Any `yval ∈ [0, 1]` satisfying the `y`-linearization constraints for binary `x` is
automatically binary. -/
theorem y_isBinary_of_linearization {V : Type*} {nc : ℕ} {x : V → Fin nc → ℝ} {i j : V}
    {yval : ℝ} (hx : ∀ k : Fin nc, x i k = 0 ∨ x i k = 1)
    (hy : ∀ k : Fin nc, x j k = 0 ∨ x j k = 1)
    (hy0 : 0 ≤ yval) (hy1 : yval ≤ 1)
    (hlin : (∀ k : Fin nc, x i k + x j k - 1 ≤ yval) ∧ yval ≤ ∑ k : Fin nc, x i k * x j k) :
    isBinary yval := by
  classical
  rw [isBinary_iff, (y_linearization_iff hx hy hy0 hy1).mp hlin]
  split_ifs <;> simp

/-! ### Induced Coalitions and Stability Constraint Equivalences -/

/-- Coalition `S_k = {i ∈ V | x_{ik} = 1}` induced by binary assignment variables `x`. -/
def coalitionOf {V : Type*} [Fintype V] {nc : ℕ} (x : V → Fin nc → ℝ) (k : Fin nc) : Finset V :=
  @Finset.filter V (fun i ↦ x i k = 1) (Classical.decPred _) Finset.univ

theorem coalitionOf_def {V : Type*} [Fintype V] {nc : ℕ} (x : V → Fin nc → ℝ) (k : Fin nc)
    [DecidablePred (fun i ↦ x i k = 1)] :
    coalitionOf x k = Finset.univ.filter (fun i ↦ x i k = 1) := by
  ext i
  simp [coalitionOf]

@[simp]
theorem mem_coalitionOf {V : Type*} [Fintype V] {nc : ℕ} {x : V → Fin nc → ℝ} {k : Fin nc}
    {i : V} :
    i ∈ coalitionOf x k ↔ x i k = 1 := by
  simp [coalitionOf]

/-- The sum of binary indicators `∑_i x_{ik}` equals the cardinality of the induced coalition
`coalitionOf x k`. -/
theorem sum_x_eq_card_coalitionOf {V : Type*} [Fintype V] {nc : ℕ} {x : V → Fin nc → ℝ}
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1) (k : Fin nc) :
    ∑ i : V, x i k = ((coalitionOf x k).card : ℝ) := by
  classical
  have hterm : ∀ i : V, x i k = if i ∈ coalitionOf x k then 1 else 0 := by
    intro i
    rcases hx i k with h0 | h1
    · have hni : i ∉ coalitionOf x k := by simp [mem_coalitionOf, h0]
      simp [h0, hni]
    · have hi : i ∈ coalitionOf x k := by simp [mem_coalitionOf, h1]
      simp [h1, hi]
  simp_rw [hterm]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem sum_in_coalition_eq {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) {x : V → Fin nc → ℝ} (hx : ∀ i k, x i k = 0 ∨ x i k = 1)
    (k : Fin nc) (i : V) :
    ∑ j ∈ Finset.univ.erase i, x j k * W i j = ∑ j ∈ (coalitionOf x k).erase i, W i j := by
  classical
  have hfilter : (coalitionOf x k).erase i =
      (Finset.univ.erase i).filter (fun j ↦ x j k = 1) := by
    ext j
    simp [mem_coalitionOf, and_comm]
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hx j k with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem sum_out_coalition_eq {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) {x : V → Fin nc → ℝ} (hx : ∀ i k, x i k = 0 ∨ x i k = 1)
    (k : Fin nc) (i : V) :
    ∑ j ∈ Finset.univ.erase i, (1 - x j k) * W i j =
      ∑ j ∈ (insert i (Finset.univ \ coalitionOf x k)).erase i, W i j := by
  classical
  have hfilter : (insert i (Finset.univ \ coalitionOf x k)).erase i =
      (Finset.univ.erase i).filter (fun j ↦ x j k ≠ 1) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
      mem_coalitionOf, true_and, Finset.mem_filter]
    tauto
  rw [hfilter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hx j k with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem sum_in_add_out {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    (W : V → V → ℝ) (x : V → Fin nc → ℝ) (k : Fin nc) (i : V) :
    (∑ j ∈ Finset.univ.erase i, x j k * W i j) +
        (∑ j ∈ Finset.univ.erase i, (1 - x j k) * W i j) =
      ∑ j ∈ Finset.univ.erase i, W i j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact equivalence between the quadratic stability inequality and cooperative-game coalition
stability `IsStableCoalition` for arbitrary (possibly signed) edge weights `W`. -/
theorem quadStability_iff_isStableCoalition {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} (hx : ∀ i k, x i k = 0 ∨ x i k = 1) (k : Fin nc) :
    (∀ i : V, 0 ≤ x i k * ((∑ j ∈ Finset.univ.erase i, x j k * W i j) -
        ∑ j ∈ Finset.univ.erase i, (1 - x j k) * W i j)) ↔
      IsStableCoalition W (coalitionOf x k) := by
  rw [isStableCoalition_iff]
  constructor
  · intro h i hi
    rw [mem_coalitionOf] at hi
    have hqi := h i
    rw [hi, one_mul, sum_in_coalition_eq W hx k i, sum_out_coalition_eq W hx k i] at hqi
    rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
    linarith
  · intro h i
    rcases hx i k with h0 | h1
    · simp [h0]
    · have hi : i ∈ coalitionOf x k := mem_coalitionOf.mpr h1
      have hsi := h i hi
      rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def] at hsi
      rw [h1, one_mul, sum_in_coalition_eq W hx k i, sum_out_coalition_eq W hx k i]
      linarith

/-- Exact equivalence between the Jonnalagadda--Kuppusamy linear stability constraint
(`\label{cns:stbl}`) and `IsStableCoalition` when all off-diagonal weights `W_{ij}` are
nonnegative. -/
theorem linearStabilityJK_iff_isStableCoalition {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j)
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1) (k : Fin nc) :
    (∀ i : V, (∑ j ∈ Finset.univ.erase i, W i j * x i k) / 2 ≤
        ∑ j ∈ Finset.univ.erase i, x j k * W i j) ↔
      IsStableCoalition W (coalitionOf x k) := by
  rw [← quadStability_iff_isStableCoalition hx k]
  constructor
  · intro h i
    rcases hx i k with h0 | h1
    · simp [h0]
    · have hi := h i
      have hsum := sum_in_add_out W x k i
      have hlhs : ∑ j ∈ Finset.univ.erase i, W i j * x i k =
          ∑ j ∈ Finset.univ.erase i, W i j := by
        simp [h1]
      rw [hlhs] at hi
      rw [h1, one_mul]
      linarith
  · intro h i
    rcases hx i k with h0 | h1
    · have hlhs : (∑ j ∈ Finset.univ.erase i, W i j * x i k) / 2 = 0 := by simp [h0]
      rw [hlhs]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hWij : 0 ≤ W i j := hW i j hne
      rcases hx j k with hj0 | hj1
      · simp [hj0]
      · simpa [hj1] using hWij
    · have hi := h i
      have hsum := sum_in_add_out W x k i
      have hlhs : ∑ j ∈ Finset.univ.erase i, W i j * x i k =
          ∑ j ∈ Finset.univ.erase i, W i j := by
        simp [h1]
      rw [h1, one_mul] at hi
      rw [hlhs]
      linarith

/-- Exact equivalence between the signed-weight linear stability constraint
(`\label{cons:stability}`) and `IsStableCoalition` for arbitrary signed weight matrices `W`. -/
theorem linearStabilityMod_iff_isStableCoalition {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    {W : V → V → ℝ} [∀ i, DecidablePred (fun j ↦ W i j < 0)] {x : V → Fin nc → ℝ}
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1) (k : Fin nc) :
    (∀ i : V,
        x i k * ((∑ j ∈ Finset.univ.erase i, W i j) / 2) +
          (1 - x i k) * (∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ W i j < 0), W i j) ≤
          ∑ j ∈ Finset.univ.erase i, W i j * x j k) ↔
      IsStableCoalition W (coalitionOf x k) := by
  rw [← quadStability_iff_isStableCoalition hx k]
  have hcomm : ∀ i : V,
      ∑ j ∈ Finset.univ.erase i, W i j * x j k = ∑ j ∈ Finset.univ.erase i, x j k * W i j := by
    intro i
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro h i
    rcases hx i k with h0 | h1
    · simp [h0]
    · have hi := h i
      rw [h1, one_mul, sub_self, zero_mul, add_zero, hcomm i] at hi
      have hsum := sum_in_add_out W x k i
      rw [h1, one_mul]
      linarith
  · intro h i
    rcases hx i k with h0 | h1
    · rw [h0, zero_mul, sub_zero, one_mul, zero_add, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hneg
      · rcases hx j k with hj0 | hj1
        · rw [hj0, mul_zero]
          exact le_of_lt hneg
        · rw [hj1, mul_one]
      · have hnn : 0 ≤ W i j := not_lt.mp hneg
        rcases hx j k with hj0 | hj1
        · simp [hj0]
        · simpa [hj1] using hnn
    · have hi := h i
      rw [h1, one_mul] at hi
      have hsum := sum_in_add_out W x k i
      rw [h1, one_mul, sub_self, zero_mul, add_zero, hcomm i]
      linarith

/-- Explicit 2-vertex counterexample showing that the nonnegative-weight linearization
`\label{cns:stbl}` fails to be equivalent to `IsStableCoalition` when `W` has negative entries,
motivating the signed-weight stability constraint `\label{cons:stability}`. -/
theorem linearStabilityJK_not_equiv_of_neg :
    ∃ (W : Fin 2 → Fin 2 → ℝ) (x : Fin 2 → Fin 1 → ℝ),
      (∀ i j, W i j = W j i) ∧
      (∀ i, W i i = 0) ∧
      (∀ i k, x i k = 0 ∨ x i k = 1) ∧
      IsStableCoalition W (coalitionOf x 0) ∧
      ¬ (∀ i : Fin 2, (∑ j ∈ Finset.univ.erase i, W i j * x i 0) / 2 ≤
          ∑ j ∈ Finset.univ.erase i, x j 0 * W i j) := by
  let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else -1
  let x : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  refine ⟨W, x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [W]
  · intro i
    simp [W]
  · intro i k
    fin_cases i <;> simp [x]
  · rw [isStableCoalition_iff]
    intro i hi
    rw [mem_coalitionOf] at hi
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
      have hS : coalitionOf x 0 = ({0} : Finset (Fin 2)) := by
        ext j
        fin_cases j <;> simp [x]
      rw [hS]
      have hcomp :
          (insert (0 : Fin 2) (Finset.univ \ ({0} : Finset (Fin 2)))).erase 0 = {1} := by
        decide
      rw [hcomp]
      simp [W]
    · simp [x] at hi
  · intro h
    have h1 := h 1
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase] at h1
    simp [W, x] at h1
    linarith

/-! ### Non-Inclusion and Symmetry-Breaking Constraints -/

private theorem sum_diff_eq_card_sdiff {V : Type*} [Fintype V] [DecidableEq V] {nc : ℕ}
    {x : V → Fin nc → ℝ} (hx : ∀ i k, x i k = 0 ∨ x i k = 1) (k r : Fin nc) :
    ∑ j : V, x j r * (1 - x j k) = ((coalitionOf x r \ coalitionOf x k).card : ℝ) := by
  have hterm : ∀ j : V,
      x j r * (1 - x j k) = if j ∈ coalitionOf x r \ coalitionOf x k then 1 else 0 := by
    intro j
    rcases hx j r with hr0 | hr1 <;> rcases hx j k with hk0 | hk1
    · have hj : j ∉ coalitionOf x r \ coalitionOf x k := by simp [mem_coalitionOf, hr0]
      simp [hr0, hj]
    · have hj : j ∉ coalitionOf x r \ coalitionOf x k := by simp [mem_coalitionOf, hr0]
      simp [hr0, hj]
    · have hj : j ∈ coalitionOf x r \ coalitionOf x k := by simp [mem_coalitionOf, hr1, hk0]
      simp [hr1, hk0, hj]
    · have hj : j ∉ coalitionOf x r \ coalitionOf x k := by simp [mem_coalitionOf, hk1]
      simp [hr1, hk1, hj]
  simp_rw [hterm]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Equivalence between the non-inclusion constraint (`\label{cns:dcoal}` with
`h_{jkr} = x_{jr}(1 - x_{jk})`) and non-containment of a nonempty coalition `S_r` inside `S_k`. -/
theorem nonInclusion_iff {V : Type*} [Fintype V] {nc : ℕ} {x : V → Fin nc → ℝ}
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1) (k r : Fin nc) :
    (∀ i : V, x i r ≤ ∑ j : V, x j r * (1 - x j k)) ↔
      ((coalitionOf x r).Nonempty → ¬ coalitionOf x r ⊆ coalitionOf x k) := by
  classical
  simp_rw [sum_diff_eq_card_sdiff hx k r]
  constructor
  · intro h ⟨i, hi⟩ hsub
    have hxi : x i r = 1 := mem_coalitionOf.mp hi
    have hcard : (coalitionOf x r \ coalitionOf x k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact hsub
    have hi' := h i
    rw [hxi, hcard, Nat.cast_zero] at hi'
    linarith
  · intro h i
    rcases hx i r with h0 | h1
    · rw [h0]
      exact Nat.cast_nonneg _
    · rw [h1]
      have hne : (coalitionOf x r).Nonempty := ⟨i, mem_coalitionOf.mpr h1⟩
      have hnsub : ¬ coalitionOf x r ⊆ coalitionOf x k := h hne
      have hsdiff : (coalitionOf x r \ coalitionOf x k).Nonempty := by
        rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      have hpos : 1 ≤ (coalitionOf x r \ coalitionOf x k).card :=
        Finset.one_le_card.mpr hsdiff
      exact_mod_cast hpos

private theorem card_antitone_of_order {V : Type*} [Fintype V] {nc : ℕ} {x : V → Fin nc → ℝ}
    (hx : ∀ i k, x i k = 0 ∨ x i k = 1)
    (hord : ∀ k : Fin nc, ∀ hk : k.1 + 1 < nc,
      ∑ i : V, x i ⟨k.1 + 1, hk⟩ ≤ ∑ i : V, x i k)
    {k r : Fin nc} (hle : k ≤ r) :
    (coalitionOf x r).card ≤ (coalitionOf x k).card := by
  have hstep : ∀ n : ℕ, ∀ (a b : Fin nc), b.1 = a.1 + n →
      (coalitionOf x b).card ≤ (coalitionOf x a).card := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      have heq : b = a := Fin.ext (by omega)
      rw [heq]
    | succ m ih =>
      intro a b hab
      have hmid : a.1 + m < nc := by omega
      let mid : Fin nc := ⟨a.1 + m, hmid⟩
      have hmid_val : mid.1 = a.1 + m := rfl
      have h1 : (coalitionOf x mid).card ≤ (coalitionOf x a).card := ih a mid rfl
      have hnext : mid.1 + 1 < nc := by omega
      have h2real := hord mid hnext
      rw [sum_x_eq_card_coalitionOf hx, sum_x_eq_card_coalitionOf hx] at h2real
      have h2 : (coalitionOf x ⟨mid.1 + 1, hnext⟩).card ≤ (coalitionOf x mid).card := by
        exact_mod_cast h2real
      have hb : b = ⟨mid.1 + 1, hnext⟩ := Fin.ext (by omega)
      rw [hb]
      exact le_trans h2 h1
  exact hstep (r.1 - k.1) k r (by have : k.1 ≤ r.1 := hle; omega)

/-- Together, the upper-triangular non-inclusion constraints (`\label{cns:dcoal}` for `k < r`) and
the cardinality symmetry-breaking constraints (`\label{orden}`) rule out mutual inclusion in both
directions between any two distinct nonempty coalitions. -/
theorem no_mutual_inclusion_of_nonInclusion_and_order {V : Type*} [Fintype V] {nc : ℕ}
    {x : V → Fin nc → ℝ} (hx : ∀ i k, x i k = 0 ∨ x i k = 1)
    (hnoninc : ∀ k r : Fin nc, k < r → ∀ i : V, x i r ≤ ∑ j : V, x j r * (1 - x j k))
    (hord : ∀ k : Fin nc, ∀ hk : k.1 + 1 < nc,
      ∑ i : V, x i ⟨k.1 + 1, hk⟩ ≤ ∑ i : V, x i k)
    {k r : Fin nc} (hne : k ≠ r)
    (hk : (coalitionOf x k).Nonempty) (hr : (coalitionOf x r).Nonempty) :
    ¬ coalitionOf x k ⊆ coalitionOf x r := by
  intro hsub
  rcases lt_or_gt_of_ne hne with hkr | hrk
  · have hcard : (coalitionOf x r).card ≤ (coalitionOf x k).card :=
      card_antitone_of_order hx hord (le_of_lt hkr)
    have heq : coalitionOf x k = coalitionOf x r :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hns := (nonInclusion_iff hx k r).mp (hnoninc k r hkr) hr
    exact hns (by rw [heq])
  · exact (nonInclusion_iff hx r k).mp (hnoninc r k hrk) hk hsub

/-- Distinct nonempty communities under non-inclusion and cardinality ordering are pairwise
distinct sets. -/
theorem coalitionOf_ne_of_nonInclusion_and_order {V : Type*} [Fintype V] {nc : ℕ}
    {x : V → Fin nc → ℝ} (hx : ∀ i k, x i k = 0 ∨ x i k = 1)
    (hnoninc : ∀ k r : Fin nc, k < r → ∀ i : V, x i r ≤ ∑ j : V, x j r * (1 - x j k))
    (hord : ∀ k : Fin nc, ∀ hk : k.1 + 1 < nc,
      ∑ i : V, x i ⟨k.1 + 1, hk⟩ ≤ ∑ i : V, x i k)
    {k r : Fin nc} (hne : k ≠ r)
    (hk : (coalitionOf x k).Nonempty) (hr : (coalitionOf x r).Nonempty) :
    coalitionOf x k ≠ coalitionOf x r := by
  intro heq
  exact no_mutual_inclusion_of_nonInclusion_and_order hx hnoninc hord hne hk hr (by rw [heq])

/-! ### MILP Feasible Sets (`F_{Sh-JK}` and `F_{Sh-Mod}^*`) and Objective Equivalences -/

/-- Feasible region of the Jonnalagadda--Kuppusamy MILP formulation `F_{Sh-JK}` bundling
constraints `(5)`--`(10)` and `(12)`--`(18)` (`\label{cons:jonnalagadda3}`--`\label{inclusion5}`).
-/
structure IsFeasibleShJK {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (x : V → Fin nc → ℝ) (z : V → V → Fin nc → ℝ)
    (h : V → Fin nc → Fin nc → ℝ) : Prop where
  z_le_left : ∀ i j : V, i < j → ∀ k : Fin nc, z i j k ≤ x i k
  z_le_right : ∀ i j : V, i < j → ∀ k : Fin nc, z i j k ≤ x j k
  z_ge : ∀ i j : V, i < j → ∀ k : Fin nc, x i k + x j k - z i j k ≤ 1
  stability : ∀ i : V, ∀ k : Fin nc,
    (∑ j ∈ Finset.univ.erase i, W i j * x i k) / 2 ≤ ∑ j ∈ Finset.univ.erase i, x j k * W i j
  nonInclusion : ∀ k r : Fin nc, k < r → ∀ i : V, x i r ≤ ∑ j : V, h j k r
  order : ∀ k : Fin nc, ∀ hk : k.1 + 1 < nc, ∑ i : V, x i ⟨k.1 + 1, hk⟩ ≤ ∑ i : V, x i k
  cover : ∀ i : V, 1 ≤ ∑ k : Fin nc, x i k
  h_le_sub : ∀ i : V, ∀ k r : Fin nc, k < r → h i k r ≤ 1 - x i k
  h_le_right : ∀ i : V, ∀ k r : Fin nc, k < r → h i k r ≤ x i r
  h_ge : ∀ i : V, ∀ k r : Fin nc, k < r → x i r - x i k - h i k r ≤ 0
  x_binary : ∀ i : V, ∀ k : Fin nc, isBinary (x i k)
  z_bounds : ∀ i j : V, i ≠ j → ∀ k : Fin nc, 0 ≤ z i j k ∧ z i j k ≤ 1
  h_bounds : ∀ i : V, ∀ k r : Fin nc, k < r → 0 ≤ h i k r ∧ h i k r ≤ 1

/-- Objective function `\sum_{k} \sum_{i < j} z_{ijk} W_{ij}` of formulation `F_{Sh-JK}`
(`\label{func:jonnalagadda}`). -/
def objShJK {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (z : V → V → Fin nc → ℝ) : ℝ :=
  ∑ k : Fin nc, ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), z i j k * W i j

theorem objShJK_def {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (z : V → V → Fin nc → ℝ) :
    objShJK W z =
      ∑ k : Fin nc, ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), z i j k * W i j := by
  rfl

/-- Feasible region of the modularity-game MILP formulation `F_{Sh-Mod}^*` (and `F_{Sh-Mod}'`
when instantiated with approximate modularity weights) bundling constraints `(5)`--`(7)`, `(10)`,
`(12)`, `(16)`--`(17)`, and `(20)`--`(24)`. -/
structure IsFeasibleShMod {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (p : ℕ) (x : V → Fin nc → ℝ) (z : V → V → Fin nc → ℝ)
    (y : V → V → ℝ) : Prop where
  z_le_left : ∀ i j : V, i < j → ∀ k : Fin nc, z i j k ≤ x i k
  z_le_right : ∀ i j : V, i < j → ∀ k : Fin nc, z i j k ≤ x j k
  z_ge : ∀ i j : V, i < j → ∀ k : Fin nc, x i k + x j k - z i j k ≤ 1
  order : ∀ k : Fin nc, ∀ hk : k.1 + 1 < nc, ∑ i : V, x i ⟨k.1 + 1, hk⟩ ≤ ∑ i : V, x i k
  cover : ∀ i : V, 1 ≤ ∑ k : Fin nc, x i k
  x_binary : ∀ i : V, ∀ k : Fin nc, isBinary (x i k)
  z_bounds : ∀ i j : V, i ≠ j → ∀ k : Fin nc, 0 ≤ z i j k ∧ z i j k ≤ 1
  stability : ∀ i : V, ∀ k : Fin nc,
    x i k * ((∑ j ∈ Finset.univ.erase i, W i j) / 2) +
      (1 - x i k) *
        (∑ j ∈ @Finset.filter V (fun j ↦ W i j < 0) (Classical.decPred _)
          (Finset.univ.erase i), W i j) ≤
      ∑ j ∈ Finset.univ.erase i, W i j * x j k
  maxOverlap : ∀ i : V, ∑ k : Fin nc, x i k ≤ (p : ℝ)
  y_ge : ∀ i j : V, i < j → ∀ k : Fin nc, x i k + x j k - 1 ≤ y i j
  y_le : ∀ i j : V, i < j → y i j ≤ ∑ k : Fin nc, z i j k
  y_bounds : ∀ i j : V, i < j → 0 ≤ y i j ∧ y i j ≤ 1

/-- Objective function `\sum_{i < j} W_{ij} y_{ij}` of formulation `F_{Sh-Mod}^*`
(`\label{func:shapley}`). -/
def objShMod {V : Type*} [Fintype V] [LinearOrder V]
    (W : V → V → ℝ) (y : V → V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), W i j * y i j

theorem objShMod_def {V : Type*} [Fintype V] [LinearOrder V]
    (W : V → V → ℝ) (y : V → V → ℝ) :
    objShMod W y = ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), W i j * y i j := by
  rfl

/-- Combinatorial cover objective `f^*(\Pi) = \sum_{i < j,\, \exists k,\, i, j \in S_k} W_{ij}`
summing the weights of unordered pairs sharing at least one community without double counting. -/
def coverObjective {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) : ℝ :=
  ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
    if ∃ k : Fin nc, i ∈ S k ∧ j ∈ S k then W i j else 0

theorem coverObjective_def {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) :
    coverObjective W S =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        if ∃ k : Fin nc, i ∈ S k ∧ j ∈ S k then W i j else 0 := by
  rfl

/-- In any `F_{Sh-JK}` feasible solution, `z_{ijk} = x_{ik} x_{jk}` for all `i < j`. -/
theorem IsFeasibleShJK.z_eq_mul {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ}
    {h : V → Fin nc → Fin nc → ℝ} (hf : IsFeasibleShJK W x z h)
    {i j : V} (hij : i < j) (k : Fin nc) :
    z i j k = x i k * x j k := by
  have hb := hf.z_bounds i j (ne_of_lt hij) k
  exact (z_linearization_iff (hf.x_binary i k) (hf.x_binary j k) hb.1 hb.2).mp
    ⟨hf.z_le_left i j hij k, hf.z_le_right i j hij k, hf.z_ge i j hij k⟩

/-- In any `F_{Sh-JK}` feasible solution, `h_{ikr} = x_{ir} (1 - x_{ik})` for all `k < r`. -/
theorem IsFeasibleShJK.h_eq_mul {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ}
    {h : V → Fin nc → Fin nc → ℝ} (hf : IsFeasibleShJK W x z h)
    (i : V) {k r : Fin nc} (hkr : k < r) :
    h i k r = x i r * (1 - x i k) := by
  have hb := hf.h_bounds i k r hkr
  exact (h_linearization_iff (hf.x_binary i k) (hf.x_binary i r) hb.1 hb.2).mp
    ⟨hf.h_le_sub i k r hkr, hf.h_le_right i k r hkr, hf.h_ge i k r hkr⟩

/-- Every community induced by a feasible `F_{Sh-JK}` solution is a stable coalition whenever
off-diagonal weights are nonnegative. -/
theorem IsFeasibleShJK.coalition_stable {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ}
    {h : V → Fin nc → Fin nc → ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W i j)
    (hf : IsFeasibleShJK W x z h) (k : Fin nc) :
    IsStableCoalition W (coalitionOf x k) :=
  (linearStabilityJK_iff_isStableCoalition hW hf.x_binary k).mp (fun i ↦ hf.stability i k)

/-- No nonempty community induced by a feasible `F_{Sh-JK}` solution is contained in another
distinct nonempty community. -/
theorem IsFeasibleShJK.no_mutual_inclusion {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ}
    {h : V → Fin nc → Fin nc → ℝ} (hf : IsFeasibleShJK W x z h)
    {k r : Fin nc} (hne : k ≠ r)
    (hk : (coalitionOf x k).Nonempty) (hr : (coalitionOf x r).Nonempty) :
    ¬ coalitionOf x k ⊆ coalitionOf x r := by
  have hni : ∀ a b : Fin nc, a < b → ∀ i : V, x i b ≤ ∑ j : V, x j b * (1 - x j a) := by
    intro a b hab i
    have hi := hf.nonInclusion a b hab i
    refine le_trans hi (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ ↦ hf.h_eq_mul j hab
  exact no_mutual_inclusion_of_nonInclusion_and_order hf.x_binary hni hf.order hne hk hr

/-- In any `F_{Sh-Mod}^*` feasible solution, `z_{ijk} = x_{ik} x_{jk}` for all `i < j`. -/
theorem IsFeasibleShMod.z_eq_mul {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ} {y : V → V → ℝ}
    (hf : IsFeasibleShMod W p x z y) {i j : V} (hij : i < j) (k : Fin nc) :
    z i j k = x i k * x j k := by
  have hb := hf.z_bounds i j (ne_of_lt hij) k
  exact (z_linearization_iff (hf.x_binary i k) (hf.x_binary j k) hb.1 hb.2).mp
    ⟨hf.z_le_left i j hij k, hf.z_le_right i j hij k, hf.z_ge i j hij k⟩

/-- In any `F_{Sh-Mod}^*` feasible solution, `y_{ij}` is the exact binary indicator of whether `i`
and `j` share at least one community. -/
theorem IsFeasibleShMod.y_eq_ite {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ} {y : V → V → ℝ}
    (hf : IsFeasibleShMod W p x z y) {i j : V} (hij : i < j)
    [Decidable (∃ k : Fin nc, x i k = 1 ∧ x j k = 1)] :
    y i j = if ∃ k : Fin nc, x i k = 1 ∧ x j k = 1 then 1 else 0 := by
  have hb := hf.y_bounds i j hij
  have hle : y i j ≤ ∑ k : Fin nc, x i k * x j k := by
    refine le_trans (hf.y_le i j hij) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ hf.z_eq_mul hij k
  exact (y_linearization_iff (hf.x_binary i) (hf.x_binary j) hb.1 hb.2).mp
    ⟨hf.y_ge i j hij, hle⟩

/-- Every community induced by a feasible `F_{Sh-Mod}^*` solution is a stable coalition for
arbitrary signed weights `W`. -/
theorem IsFeasibleShMod.coalition_stable {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ} {y : V → V → ℝ}
    (hf : IsFeasibleShMod W p x z y) (k : Fin nc) :
    IsStableCoalition W (coalitionOf x k) := by
  classical
  exact (linearStabilityMod_iff_isStableCoalition hf.x_binary k).mp (fun i ↦ hf.stability i k)

/-- Efficiency identity: the WGC characteristic value of a coalition `S` equals the sum of its
members' Shapley payoffs. -/
theorem wgcCharFun_eq_sum_wgcShapleyPayoff {V : Type*} [DecidableEq V]
    (W : V → V → ℝ) (S : Finset V) :
    wgcCharFun W S = ∑ i ∈ S, wgcShapleyPayoff W S i := by
  rw [wgcCharFun_def]
  simp_rw [wgcShapleyPayoff_def]
  rw [Finset.mul_sum]

private theorem sum_lt_eq_wgcCharFun {V : Type*} [LinearOrder V]
    {W : V → V → ℝ} (hW : ∀ i j, W i j = W j i) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), W i j = wgcCharFun W S := by
  have hswap :
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), W i j =
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ j < i), W i j := by
    calc
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), W i j
          = ∑ i ∈ S, ∑ j ∈ S, if i < j then W i j else 0 := by
            simp_rw [Finset.sum_filter]
      _ = ∑ j ∈ S, ∑ i ∈ S, if i < j then W i j else 0 := Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i ∈ S, if i < j then W j i else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · exact hW i j
            · rfl
      _ = ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ j < i), W i j := by
            simp_rw [Finset.sum_filter]
  have hsplit : ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j ↦ i < j), W i j) + (∑ j ∈ S.filter (fun j ↦ j < i), W i j) =
        ∑ j ∈ S.erase i, W i j := by
    intro i _
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hj, hlt⟩ | ⟨hj, hgt⟩)
        · exact ⟨ne_of_gt hlt, hj⟩
        · exact ⟨ne_of_lt hgt, hj⟩
      · rintro ⟨hne, hj⟩
        rcases lt_or_gt_of_ne hne with hgt | hlt
        · exact Or.inr ⟨hj, hgt⟩
        · exact Or.inl ⟨hj, hlt⟩
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      exact lt_asymm hj1.2 hj2.2
  have hdouble :
      2 * (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), W i j) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, W i j := by
    calc
      2 * (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), W i j)
          = (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i < j), W i j) +
              (∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ j < i), W i j) := by
            rw [two_mul, ← hswap]
      _ = ∑ i ∈ S, ((∑ j ∈ S.filter (fun j ↦ i < j), W i j) +
            (∑ j ∈ S.filter (fun j ↦ j < i), W i j)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ i ∈ S, ∑ j ∈ S.erase i, W i j := Finset.sum_congr rfl hsplit
  rw [wgcCharFun_def]
  linarith

/-- For symmetric weights `W`, the `F_{Sh-JK}` objective equals the sum of WGC characteristic
values across all induced coalitions `coalitionOf x k`. -/
theorem objShJK_eq_sum_wgcCharFun {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ}
    {h : V → Fin nc → Fin nc → ℝ}
    (hW : ∀ i j, W i j = W j i) (hf : IsFeasibleShJK W x z h) :
    objShJK W z = ∑ k : Fin nc, wgcCharFun W (coalitionOf x k) := by
  classical
  rw [objShJK_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sum_lt_eq_wgcCharFun hW (coalitionOf x k)]
  have hinner : ∀ i : V,
      ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), z i j k * W i j =
        if i ∈ coalitionOf x k then
          ∑ j ∈ (coalitionOf x k).filter (fun j ↦ i < j), W i j
        else 0 := by
    intro i
    rcases hf.x_binary i k with h0 | h1
    · have hni : i ∉ coalitionOf x k := by simp [mem_coalitionOf, h0]
      simp only [hni, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [hf.z_eq_mul hij k, h0, zero_mul, zero_mul]
    · have hi : i ∈ coalitionOf x k := mem_coalitionOf.mpr h1
      simp only [hi, ↓reduceIte]
      have hfilt : (coalitionOf x k).filter (fun j ↦ i < j) =
          (Finset.univ.filter (fun j ↦ i < j)).filter (fun j ↦ x j k = 1) := by
        ext j
        simp [mem_coalitionOf, and_comm]
      conv_rhs => rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [hf.z_eq_mul hij k, h1, one_mul]
      rcases hf.x_binary j k with hj0 | hj1
      · simp [hj0]
      · simp [hj1]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- For symmetric weights `W`, the `F_{Sh-JK}` objective equals the total Shapley payoff summed
over all communities and their member vertices. -/
theorem objShJK_eq_sum_wgcShapleyPayoff {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ}
    {h : V → Fin nc → Fin nc → ℝ}
    (hW : ∀ i j, W i j = W j i) (hf : IsFeasibleShJK W x z h) :
    objShJK W z =
      ∑ k : Fin nc, ∑ i ∈ coalitionOf x k, wgcShapleyPayoff W (coalitionOf x k) i := by
  rw [objShJK_eq_sum_wgcCharFun hW hf]
  refine Finset.sum_congr rfl fun k _ ↦ wgcCharFun_eq_sum_wgcShapleyPayoff W (coalitionOf x k)

/-- For any feasible `F_{Sh-Mod}^*` solution, the MILP objective equals the non-double-counting
cover objective `coverObjective W (coalitionOf x)`. -/
theorem objShMod_eq_coverObjective {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    {W : V → V → ℝ} {p : ℕ} {x : V → Fin nc → ℝ} {z : V → V → Fin nc → ℝ} {y : V → V → ℝ}
    (hf : IsFeasibleShMod W p x z y) :
    objShMod W y = coverObjective W (coalitionOf x) := by
  classical
  rw [objShMod_def, coverObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [hf.y_eq_ite hij]
  simp only [mem_coalitionOf]
  split_ifs <;> simp

/-- Proper-inclusion invariance of the cover objective: if community `S k₂` is contained in
another distinct community `S k₁`, clearing `S k₂` to `∅` leaves `coverObjective W S`
unchanged. -/
theorem coverObjective_erase_subset {V : Type*} [Fintype V] [LinearOrder V] {nc : ℕ}
    (W : V → V → ℝ) (S : Fin nc → Finset V) {k₁ k₂ : Fin nc}
    (hne : k₁ ≠ k₂) (hsub : S k₂ ⊆ S k₁) :
    coverObjective W (Function.update S k₂ ∅) = coverObjective W S := by
  rw [coverObjective_def, coverObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff :
      (∃ k : Fin nc, i ∈ Function.update S k₂ ∅ k ∧ j ∈ Function.update S k₂ ∅ k) ↔
        (∃ k : Fin nc, i ∈ S k ∧ j ∈ S k) := by
    constructor
    · rintro ⟨k, hi, hj⟩
      by_cases hk : k = k₂
      · subst hk
        simp at hi
      · rw [Function.update_of_ne hk] at hi hj
        exact ⟨k, hi, hj⟩
    · rintro ⟨k, hi, hj⟩
      by_cases hk : k = k₂
      · subst hk
        refine ⟨k₁, ?_, ?_⟩
        · rw [Function.update_of_ne hne]
          exact hsub hi
        · rw [Function.update_of_ne hne]
          exact hsub hj
      · refine ⟨k, ?_, ?_⟩ <;> rwa [Function.update_of_ne hk]
  simp [hiff]

/-! ### Joint Non-Vacuity on Concrete 4-Vertex Overlapping Communities -/

private def diamondWeight (offDiag : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then offDiag
  else 1

private def overlapAssign (i : Fin 4) (k : Fin 2) : ℝ :=
  if k = 0 then (if i ≠ 3 then 1 else 0) else (if i ≠ 0 then 1 else 0)

private theorem overlapAssign_binary (i : Fin 4) (k : Fin 2) :
    isBinary (overlapAssign i k) := by
  fin_cases i <;> fin_cases k <;> simp [overlapAssign, isBinary]

private theorem coalitionOf_overlapAssign_zero :
    coalitionOf overlapAssign 0 = ({0, 1, 2} : Finset (Fin 4)) := by
  ext i
  fin_cases i <;> simp [overlapAssign]

private theorem coalitionOf_overlapAssign_one :
    coalitionOf overlapAssign 1 = ({1, 2, 3} : Finset (Fin 4)) := by
  ext i
  fin_cases i <;> simp [overlapAssign]

private theorem diamondWeight_stable {offDiag : ℝ} (hoff : offDiag ≤ 2) (k : Fin 2) :
    IsStableCoalition (diamondWeight offDiag) (coalitionOf overlapAssign k) := by
  rw [isStableCoalition_iff]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · rw [coalitionOf_overlapAssign_zero]
    intro i hi
    rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · have h1 :
          (insert (0 : Fin 4) (Finset.univ \ ({0, 1, 2} : Finset (Fin 4)))).erase 0 = {3} := by
        decide
      have h2 : ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} := by decide
      rw [h1, h2]
      simp [diamondWeight]
      linarith
    · have h1 :
          (insert (1 : Fin 4) (Finset.univ \ ({0, 1, 2} : Finset (Fin 4)))).erase 1 = {3} := by
        decide
      have h2 : ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} := by decide
      rw [h1, h2]
      simp [diamondWeight]
    · have h1 :
          (insert (2 : Fin 4) (Finset.univ \ ({0, 1, 2} : Finset (Fin 4)))).erase 2 = {3} := by
        decide
      have h2 : ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} := by decide
      rw [h1, h2]
      simp [diamondWeight]
    · simp at hi
  · rw [coalitionOf_overlapAssign_one]
    intro i hi
    rw [wgcShapleyPayoff_def, wgcShapleyPayoff_def]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simp at hi
    · have h1 :
          (insert (1 : Fin 4) (Finset.univ \ ({1, 2, 3} : Finset (Fin 4)))).erase 1 = {0} := by
        decide
      have h2 : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
      rw [h1, h2]
      simp [diamondWeight]
    · have h1 :
          (insert (2 : Fin 4) (Finset.univ \ ({1, 2, 3} : Finset (Fin 4)))).erase 2 = {0} := by
        decide
      have h2 : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
      rw [h1, h2]
      simp [diamondWeight]
    · have h1 :
          (insert (3 : Fin 4) (Finset.univ \ ({1, 2, 3} : Finset (Fin 4)))).erase 3 = {0} := by
        decide
      have h2 : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
      rw [h1, h2]
      simp [diamondWeight]
      linarith

/-- Joint non-vacuity of `IsFeasibleShJK`: there exists a symmetric nonnegative 4-vertex diamond
graph with two distinct, overlapping, stable communities of size 3 satisfying every constraint of
`F_{Sh-JK}` with strictly positive objective value. -/
theorem exists_feasibleShJK_example :
    ∃ (W : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → Fin 2 → ℝ)
      (z : Fin 4 → Fin 4 → Fin 2 → ℝ) (h : Fin 4 → Fin 2 → Fin 2 → ℝ),
      (∀ i j, W i j = W j i) ∧
      (∀ i j, 0 ≤ W i j) ∧
      IsFeasibleShJK W x z h ∧
      coalitionOf x 0 ≠ coalitionOf x 1 ∧
      (coalitionOf x 0 ∩ coalitionOf x 1).Nonempty ∧
      objShJK W z = 6 := by
  let W := diamondWeight 0
  let x := overlapAssign
  let z : Fin 4 → Fin 4 → Fin 2 → ℝ := fun i j k ↦ x i k * x j k
  let h : Fin 4 → Fin 2 → Fin 2 → ℝ := fun i k r ↦ x i r * (1 - x i k)
  have hWsym : ∀ i j, W i j = W j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W, diamondWeight]
  have hWnn : ∀ i j, 0 ≤ W i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W, diamondWeight]
  have hfeas : IsFeasibleShJK W x z h := by
    have hzlin : ∀ i j k,
        z i j k ≤ x i k ∧ z i j k ≤ x j k ∧ x i k + x j k - z i j k ≤ 1 := by
      intro i j k
      have h01 : 0 ≤ z i j k ∧ z i j k ≤ 1 := by
        rcases overlapAssign_binary i k with hi | hi <;>
          rcases overlapAssign_binary j k with hj | hj <;> simp [z, x, hi, hj]
      exact (z_linearization_iff (overlapAssign_binary i k) (overlapAssign_binary j k)
        h01.1 h01.2).mpr rfl
    have hhlin : ∀ i k r,
        h i k r ≤ 1 - x i k ∧ h i k r ≤ x i r ∧ x i r - x i k - h i k r ≤ 0 := by
      intro i k r
      have h01 : 0 ≤ h i k r ∧ h i k r ≤ 1 := by
        rcases overlapAssign_binary i k with hk | hk <;>
          rcases overlapAssign_binary i r with hr | hr <;> simp [h, x, hk, hr]
      exact (h_linearization_iff (overlapAssign_binary i k) (overlapAssign_binary i r)
        h01.1 h01.2).mpr rfl
    refine
      { z_le_left := fun i j _ k ↦ (hzlin i j k).1
        z_le_right := fun i j _ k ↦ (hzlin i j k).2.1
        z_ge := fun i j _ k ↦ (hzlin i j k).2.2
        stability := fun i k ↦
          (linearStabilityJK_iff_isStableCoalition (fun a b _ ↦ hWnn a b)
            overlapAssign_binary k).mpr (diamondWeight_stable (by norm_num) k) i
        nonInclusion := fun k r hkr i ↦ by
          rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;>
            rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
          · exact False.elim (lt_irrefl _ hkr)
          · have hsum : ∑ j : Fin 4, h j 0 1 = 1 := by
              rw [Fin.sum_univ_four]
              simp [h, x, overlapAssign]
            rw [hsum]
            rcases overlapAssign_binary i 1 with h0 | h1 <;> linarith
          · exact False.elim (by simp at hkr)
          · exact False.elim (lt_irrefl _ hkr)
        order := fun k hk ↦ by
          rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
          · simp [Fin.sum_univ_four, x, overlapAssign]
          · exact False.elim (by simp at hk)
        cover := fun i ↦ by
          fin_cases i <;> simp [Fin.sum_univ_two, x, overlapAssign]
        h_le_sub := fun i k r _ ↦ (hhlin i k r).1
        h_le_right := fun i k r _ ↦ (hhlin i k r).2.1
        h_ge := fun i k r _ ↦ (hhlin i k r).2.2
        x_binary := overlapAssign_binary
        z_bounds := fun i j _ k ↦ by
          rcases overlapAssign_binary i k with hi | hi <;>
            rcases overlapAssign_binary j k with hj | hj <;> simp [z, x, hi, hj]
        h_bounds := fun i k r _ ↦ by
          rcases overlapAssign_binary i k with hk | hk <;>
            rcases overlapAssign_binary i r with hr | hr <;> simp [h, x, hk, hr] }
  refine ⟨W, x, z, h, hWsym, hWnn, hfeas, ?_, ?_, ?_⟩
  · rw [coalitionOf_overlapAssign_zero, coalitionOf_overlapAssign_one]
    decide
  · rw [coalitionOf_overlapAssign_zero, coalitionOf_overlapAssign_one]
    exact ⟨1, by decide⟩
  · rw [objShJK_eq_sum_wgcCharFun hWsym hfeas, Fin.sum_univ_two,
      coalitionOf_overlapAssign_zero, coalitionOf_overlapAssign_one,
      wgcCharFun_def, wgcCharFun_def]
    have h0 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)),
        ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)).erase i, W i j = 6 := by
      have he0 : ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} := by decide
      have he1 : ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} := by decide
      have he2 : ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} := by decide
      simp [he0, he1, he2, W, diamondWeight]
      norm_num
    have h1 : ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
        ∑ j ∈ ({1, 2, 3} : Finset (Fin 4)).erase i, W i j = 6 := by
      have he1 : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
      have he2 : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
      have he3 : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
      simp [he1, he2, he3, W, diamondWeight]
      norm_num
    rw [h0, h1]
    norm_num

/-- Joint non-vacuity of `IsFeasibleShMod`: there exists a signed symmetric 4-vertex weight matrix
(taking both positive and negative values) with two distinct, overlapping, stable communities of
size 3 satisfying every constraint of `F_{Sh-Mod}^*` for `p = 2`, whose non-double-counting
objective equals `5`. -/
theorem exists_feasibleShMod_example :
    ∃ (W : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → Fin 2 → ℝ)
      (z : Fin 4 → Fin 4 → Fin 2 → ℝ) (y : Fin 4 → Fin 4 → ℝ),
      (∀ i j, W i j = W j i) ∧
      (∃ i j, W i j < 0) ∧
      (∃ i j, 0 < W i j) ∧
      IsFeasibleShMod W 2 x z y ∧
      coalitionOf x 0 ≠ coalitionOf x 1 ∧
      (coalitionOf x 0 ∩ coalitionOf x 1).Nonempty ∧
      objShMod W y = 5 := by
  classical
  let W := diamondWeight (-2)
  let x := overlapAssign
  let z : Fin 4 → Fin 4 → Fin 2 → ℝ := fun i j k ↦ x i k * x j k
  let y : Fin 4 → Fin 4 → ℝ := fun i j ↦ if ∃ k : Fin 2, x i k = 1 ∧ x j k = 1 then 1 else 0
  have hWsym : ∀ i j, W i j = W j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [W, diamondWeight]
  have hfeas : IsFeasibleShMod W 2 x z y := by
    have hzlin : ∀ i j k,
        z i j k ≤ x i k ∧ z i j k ≤ x j k ∧ x i k + x j k - z i j k ≤ 1 := by
      intro i j k
      have h01 : 0 ≤ z i j k ∧ z i j k ≤ 1 := by
        rcases overlapAssign_binary i k with hi | hi <;>
          rcases overlapAssign_binary j k with hj | hj <;> simp [z, x, hi, hj]
      exact (z_linearization_iff (overlapAssign_binary i k) (overlapAssign_binary j k)
        h01.1 h01.2).mpr rfl
    have hylin : ∀ i j,
        (∀ k : Fin 2, x i k + x j k - 1 ≤ y i j) ∧ y i j ≤ ∑ k : Fin 2, z i j k := by
      intro i j
      have h01 : 0 ≤ y i j ∧ y i j ≤ 1 := by
        dsimp only [y]
        split_ifs <;> norm_num
      exact (y_linearization_iff (overlapAssign_binary i) (overlapAssign_binary j)
        h01.1 h01.2).mpr rfl
    refine
      { z_le_left := fun i j _ k ↦ (hzlin i j k).1
        z_le_right := fun i j _ k ↦ (hzlin i j k).2.1
        z_ge := fun i j _ k ↦ (hzlin i j k).2.2
        order := fun k hk ↦ by
          rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
          · simp [Fin.sum_univ_four, x, overlapAssign]
          · exact False.elim (by simp at hk)
        cover := fun i ↦ by
          fin_cases i <;> simp [Fin.sum_univ_two, x, overlapAssign]
        x_binary := overlapAssign_binary
        z_bounds := fun i j _ k ↦ by
          rcases overlapAssign_binary i k with hi | hi <;>
            rcases overlapAssign_binary j k with hj | hj <;> simp [z, x, hi, hj]
        stability := fun i k ↦
          (linearStabilityMod_iff_isStableCoalition overlapAssign_binary k).mpr
            (diamondWeight_stable (by norm_num) k) i
        maxOverlap := fun i ↦ by
          fin_cases i <;> simp [Fin.sum_univ_two, x, overlapAssign]
        y_ge := fun i j _ k ↦ (hylin i j).1 k
        y_le := fun i j _ ↦ (hylin i j).2
        y_bounds := fun i j _ ↦ by
          dsimp only [y]
          split_ifs <;> norm_num }
  refine ⟨W, x, z, y, hWsym, ⟨0, 3, by simp [W, diamondWeight]⟩,
    ⟨0, 1, by simp [W, diamondWeight]⟩, hfeas, ?_, ?_, ?_⟩
  · rw [coalitionOf_overlapAssign_zero, coalitionOf_overlapAssign_one]
    decide
  · rw [coalitionOf_overlapAssign_zero, coalitionOf_overlapAssign_one]
    exact ⟨1, by decide⟩
  · rw [objShMod_eq_coverObjective hfeas, coverObjective_def, Fin.sum_univ_four]
    have hf0 : (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (0 : Fin 4) < j) = {1, 2, 3} := by
      decide
    have hf1 : (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (1 : Fin 4) < j) = {2, 3} := by
      decide
    have hf2 : (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (2 : Fin 4) < j) = {3} := by
      decide
    have hf3 : (Finset.univ : Finset (Fin 4)).filter (fun j ↦ (3 : Fin 4) < j) = ∅ := by
      decide
    rw [hf0, hf1, hf2, hf3]
    simp [W, diamondWeight, x, overlapAssign]
    norm_num

end

end

end Papers.arxiv_2301_10580
