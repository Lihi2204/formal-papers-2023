module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jing, Markus Meister, "A fast
   algorithm for All-Pairs-Shortest-Paths suitable for neural networks", arXiv:2308.07403,
   https://arxiv.org/abs/2308.07403. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07403.Weighted

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Machine Precision, Greedy Descent, Analog Circuits, and Communicability (`arXiv:2308.07403`)

This module formalizes the remaining analytical results of Zeyu Jing and Markus Meister
(`arXiv:2308.07403`):

* **Section 3.1.2 & Section 4 (Machine precision bounds)**:
  * Lower bound `γ > δ^{1 / d_max}` (`gamma_gt_precision_bound_iff`, Eq. `eq:gamma-precision`).
  * Longest-distance feasibility condition `d_max < log δ / log γ_c`
    (`exists_gamma_between_precision_and_critical_iff`, Eq. `eq:longest-distance`) and bit-depth
    lower bound (`bit_precision_lower_bound_iff`).
* **Section 3.2 & Section 3.3 (Local distance function and greedy shortest-path descent)**:
  * Exact greedy-descent optimality and shortest-path construction
    (`exists_optimalUnweightedSuccessor`, `optimalUnweightedSuccessor_dist_eq`,
    `greedyDescent_reaches_goal_in_dist_steps`, Eq. `eq:descent`).
  * Global accuracy implies local correctness
    (`isLocallyCorrectUnweighted_of_isGloballyCorrectUnweighted`), whereas local correctness is
    strictly weaker: on the `2 × 2` grid (`C_4`), `R(γ)` is locally correct on the entire
    subcritical interval `(0, 1/2)` (`gridTwoByTwo_locallyCorrect_on_subcritical`) while failing
    global accuracy at `γ = 2/5` (`gridTwoByTwo_not_globallyCorrect_two_fifths`).
  * Weighted local correctness for arbitrary finite positive-real-weighted directed graphs
    (`exists_gamma_locallyCorrect_realWeighted`, Section 3.3).
* **Section 5 (Analog recurrent linear neural network)**:
  * Exact network solution `v = (γ⁻¹ I - A)⁻¹ u` (`inv_inv_smul_one_sub_eq`,
    `analogNetworkEq_iff_solution`, Eqs. `eq:network-output`, `eq:network-input`,
    `eq:network-solution`).
  * Unit-impulse response `v_i = γ^{1 + R_{is}(γ)}` (`analogNetwork_unitImpulse_eq_rpow_rDist`,
    `main.tex:422-433`) and strict antitonicity / equivalence between maximizing goal output and
    minimizing R-distance (`analogNetwork_output_strictAnti_rDist`, `main.tex:435-437`).
* **Section 6.1 (Resolvent-based total communicability)**:
  * Exact representation `C_r(A, γ) = ∑_{(i,j) reachable} γ^{R_{ij}(γ)}`
    (`totalCommunicability_eq_sum_rpow_rDist`), global-regime brackets
    (`totalCommunicability_brackets_of_bound`), and exact identity on unique-walk graphs
    (`totalCommunicability_eq_sum_pow_dist_of_unique_walks`, `main.tex:456,462`).
* **Non-degenerate joint-hypothesis witnesses** (`witness_unweighted_and_analog_nonvacuous`,
  `witness_realWeighted_nonvacuous`).
-/

public section

namespace Papers.arxiv_2308_07403

open Matrix MinTropical Filter Topology

variable {V : Type*}

/-! ### 1. Machine precision bounds (Section 3.1.2 & Section 4, `main.tex:321-338,381-382`) -/

/-- **Machine precision lower bound (Eq. `eq:gamma-precision`, `main.tex:326`)**: for `γ > 0`,
`δ > 0`, and `d_max > 0`, the representability inequality `γ^{d_max} > δ` is equivalent to
`γ > δ^{1 / d_max}`. -/
theorem gamma_gt_precision_bound_iff {γ δ dmax : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hd : 0 < dmax) :
    δ < γ ^ dmax ↔ δ ^ (1 / dmax) < γ := by
  have h1d : 0 < 1 / dmax := one_div_pos.mpr hd
  constructor
  · intro h
    have hpow := Real.rpow_lt_rpow hδ.le h h1d
    rw [← Real.rpow_mul hγ.le, mul_one_div_cancel hd.ne', Real.rpow_one] at hpow
    exact hpow
  · intro h
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hδ.le _) h hd
    rw [← Real.rpow_mul hδ.le, one_div_mul_cancel hd.ne', Real.rpow_one] at hpow
    exact hpow

/-- **Longest-distance compatibility bound (Eq. `eq:longest-distance`, `main.tex:334`)**: for
`0 < δ < 1`, `0 < γ_c < 1`, and `d_max > 0`, there exists `γ` simultaneously satisfying the
machine-precision lower bound `δ^{1 / d_max} < γ` and the critical-gain upper bound `γ < γ_c`
if and only if `d_max < log δ / log γ_c`. -/
theorem exists_gamma_between_precision_and_critical_iff {δ γc dmax : ℝ}
    (hδ0 : 0 < δ) (hγc0 : 0 < γc) (hγc1 : γc < 1) (hd : 0 < dmax) :
    (∃ γ : ℝ, δ ^ (1 / dmax) < γ ∧ γ < γc) ↔ dmax < Real.log δ / Real.log γc := by
  have hlogγc_neg : Real.log γc < 0 := Real.log_neg hγc0 hγc1
  rw [← exists_between_iff_lt]
  constructor
  · intro hlt
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hδ0 _) hlt
    rw [Real.log_rpow hδ0, one_div, inv_mul_lt_iff₀ hd] at hlog
    rw [lt_div_iff_of_neg hlogγc_neg]
    linarith
  · intro hlt
    rw [lt_div_iff_of_neg hlogγc_neg] at hlt
    have hlog : (1 / dmax) * Real.log δ < Real.log γc := by
      rw [one_div, inv_mul_lt_iff₀ hd]
      linarith
    rw [← Real.log_rpow hδ0] at hlog
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hδ0 _) hγc0).mp hlog
where
  exists_between_iff_lt {a b : ℝ} : a < b ↔ ∃ γ : ℝ, a < γ ∧ γ < b :=
    ⟨exists_between, fun ⟨_, ha, hb⟩ => ha.trans hb⟩

/-- **Bit-precision lower bound (Section 4, `main.tex:381-382`)**: for `δ = 2^{-b}` (`b > 0`),
`0 < γ_c < 1`, and `d_max > 0`, the compatibility bound `d_max < log(2^{-b}) / log γ_c` is
equivalent to `d_max * (log(γ_c⁻¹) / log 2) < b`. -/
theorem bit_precision_lower_bound_iff {b γc dmax : ℝ}
    (hγc0 : 0 < γc) (hγc1 : γc < 1) :
    dmax < Real.log ((2 : ℝ) ^ (-b)) / Real.log γc ↔
      dmax * (Real.log γc⁻¹ / Real.log 2) < b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogγc_neg : Real.log γc < 0 := Real.log_neg hγc0 hγc1
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_inv, lt_div_iff_of_neg hlogγc_neg]
  have hrew : dmax * (-Real.log γc / Real.log 2) < b ↔ dmax * (-Real.log γc) < b * Real.log 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hlog2]
  rw [hrew]
  constructor <;> intro h <;> linarith

/-! ### 2. Local distance function and greedy descent (Section 3.2, `main.tex:342-357`) -/

/-- Bellman lower bound along an unweighted edge: if `G.Adj i j'`, then
`unweightedDist G g i ≤ 1 + unweightedDist G g j'`. -/
private lemma unweightedDist_le_succ_of_adj [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {g i j' : V} (hadj : G.Adj i j') :
    unweightedDist G g i ≤ 1 + unweightedDist G g j' := by
  cases hdj' : unweightedDist G g j' with
  | top =>
    rw [WithTop.add_top]
    exact le_top
  | coe d' =>
    obtain ⟨hpos', _⟩ := (unweightedDist_eq_coe_iff G g j' d').mp hdj'
    obtain ⟨l', hl'len, hl'walk, hl'last⟩ := (walkCount_pos_iff_exists_walk G d' g j').mp hpos'
    have hsd := isShortestDistances_unweighted G i g
    have hle := hsd.1 ⟨j' :: l', by rw [List.getLastD_cons, hl'last], rfl⟩
    have hwalk' : IsDirectedWalk G i (j' :: l') :=
      (isDirectedWalk_cons G i j' l').mpr ⟨hadj, hl'walk⟩
    rw [Matrix.of_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
      ← intWalkWeight_eq_untrop, intWalkWeight_unweighted_of_isDirectedWalk G hwalk',
      List.length_cons, hl'len] at hle
    simpa [add_comm] using hle

/-- Existence of an exact shortest-path successor decreasing the unweighted distance by `1`
(Section 3.2, Eq. `eq:descent`, `main.tex:344-350`). -/
theorem exists_optimalUnweightedSuccessor [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {g i : V} {d : ℕ}
    (hne : i ≠ g) (hd : unweightedDist G g i = (d : WithTop ℕ)) :
    1 ≤ d ∧ ∃ j : V, IsOptimalUnweightedSuccessor G g i j ∧
      unweightedDist G g j = ((d - 1 : ℕ) : WithTop ℕ) := by
  obtain ⟨hpos, _⟩ := (unweightedDist_eq_coe_iff G g i d).mp hd
  obtain ⟨l, hlen, hwalk, hlast⟩ := (walkCount_pos_iff_exists_walk G d g i).mp hpos
  cases l with
  | nil =>
    simp only [List.getLastD_nil] at hlast
    exact absurd hlast hne
  | cons j l' =>
    have hd_pos : 1 ≤ d := by simp at hlen; omega
    obtain ⟨hadj, hwalk'⟩ := (isDirectedWalk_cons G i j l').mp hwalk
    have hlast' : l'.getLastD j = g := by rwa [List.getLastD_cons] at hlast
    have hlen' : l'.length = d - 1 := by simp at hlen; omega
    have hle_j : unweightedDist G g j ≤ ((d - 1 : ℕ) : WithTop ℕ) := by
      have hsd := isShortestDistances_unweighted G j g
      have h := hsd.1 ⟨l', hlast', rfl⟩
      rw [Matrix.of_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
        ← intWalkWeight_eq_untrop, intWalkWeight_unweighted_of_isDirectedWalk G hwalk', hlen'] at h
      exact h
    have hge_any : ∀ j' : V, G.Adj i j' → ((d - 1 : ℕ) : WithTop ℕ) ≤ unweightedDist G g j' := by
      intro j' hadj'
      have hbell := unweightedDist_le_succ_of_adj G (g := g) hadj'
      rw [hd] at hbell
      cases hdj' : unweightedDist G g j' with
      | top => exact le_top
      | coe d' =>
        rw [hdj'] at hbell
        have hnat : d ≤ 1 + d' := by
          have hbell' : ((d : ℕ) : WithTop ℕ) ≤ ((1 + d' : ℕ) : WithTop ℕ) := by
            simpa [Nat.cast_add] using hbell
          exact Nat.cast_le.mp hbell'
        change ((d - 1 : ℕ) : WithTop ℕ) ≤ ((d' : ℕ) : WithTop ℕ)
        exact Nat.cast_le.mpr (by omega)
    have hdj : unweightedDist G g j = ((d - 1 : ℕ) : WithTop ℕ) :=
      le_antisymm hle_j (hge_any j hadj)
    refine ⟨hd_pos, j, ?_, hdj⟩
    rw [isOptimalUnweightedSuccessor_iff]
    refine ⟨hadj, by rw [hdj]; exact WithTop.coe_ne_top, fun j' hadj' => ?_⟩
    rw [hdj]
    exact hge_any j' hadj'

/-- Every optimal unweighted successor of `i ≠ g` reduces the shortest distance to `g` by exactly
`1` (`main.tex:347`). -/
theorem optimalUnweightedSuccessor_dist_eq [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {g i j : V} {d : ℕ}
    (hne : i ≠ g) (hd : unweightedDist G g i = (d : WithTop ℕ))
    (hopt : IsOptimalUnweightedSuccessor G g i j) :
    unweightedDist G g j = ((d - 1 : ℕ) : WithTop ℕ) := by
  obtain ⟨_, j₀, hopt₀, hdj₀⟩ := exists_optimalUnweightedSuccessor G hne hd
  obtain ⟨hadj, _, hmin⟩ := (isOptimalUnweightedSuccessor_iff G g i j).mp hopt
  obtain ⟨hadj₀, _, hmin₀⟩ := (isOptimalUnweightedSuccessor_iff G g i j₀).mp hopt₀
  exact le_antisymm ((hmin j₀ hadj₀).trans_eq hdj₀) (hdj₀ ▸ hmin₀ j hadj)

/-- **Greedy shortest-path descent terminates in `D_{gi}` steps along an exact shortest path**
(Section 3.2, Eq. `eq:descent`, `main.tex:344-350`). -/
theorem greedyDescent_reaches_goal_in_dist_steps [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (g : V) (step : V → V)
    (hstep : ∀ u : V, u ≠ g → unweightedDist G g u ≠ ⊤ →
      IsOptimalUnweightedSuccessor G g u (step u)) :
    ∀ (d : ℕ) (i : V), unweightedDist G g i = (d : WithTop ℕ) →
      step^[d] i = g ∧
        IsDirectedWalk G i ((List.range d).map fun t => step^[t + 1] i) ∧
        ((List.range d).map fun t => step^[t + 1] i).getLastD i = g
  | 0, i, hd => by
    obtain ⟨hpos, _⟩ := (unweightedDist_eq_coe_iff G g i 0).mp hd
    obtain ⟨l, hlen, _, hlast⟩ := (walkCount_pos_iff_exists_walk G 0 g i).mp hpos
    cases l with
    | nil =>
      simp only [List.getLastD_nil] at hlast
      subst hlast
      simp
    | cons _ _ => simp at hlen
  | d + 1, i, hd => by
    have hne : i ≠ g := by
      intro heq
      subst heq
      rw [unweightedDist_self] at hd
      have : (0 : ℕ) = d + 1 := WithTop.coe_injective hd
      omega
    have hopt : IsOptimalUnweightedSuccessor G g i (step i) :=
      hstep i hne (by rw [hd]; exact WithTop.coe_ne_top)
    have hadj : G.Adj i (step i) := ((isOptimalUnweightedSuccessor_iff G g i (step i)).mp hopt).1
    have hd_next : unweightedDist G g (step i) = (d : WithTop ℕ) := by
      simpa using optimalUnweightedSuccessor_dist_eq G hne hd hopt
    obtain ⟨hiter, hwalk, hlast⟩ :=
      greedyDescent_reaches_goal_in_dist_steps G g step hstep d (step i) hd_next
    have hmap : ((List.range (d + 1)).map fun t => step^[t + 1] i) =
        step i :: ((List.range d).map fun t => step^[t + 1] (step i)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.iterate_zero_apply, Function.comp_def, Function.iterate_succ_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hiter
    · rw [hmap, isDirectedWalk_cons]
      exact ⟨hadj, hwalk⟩
    · rw [hmap, List.getLastD_cons]
      exact hlast

/-- Whenever `g` is reachable from `i ≠ g`, there exists an R-distance-minimizing successor. -/
theorem exists_rDistOptimalSuccessor [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) {g i : V}
    (hne : i ≠ g) (hreach : unweightedDist G g i ≠ ⊤) :
    ∃ j : V, IsRDistOptimalSuccessor G γ g i j := by
  let S : Finset V := Finset.univ.filter fun j => G.Adj i j ∧ unweightedDist G g j ≠ ⊤
  have hS : S.Nonempty := by
    cases hd : unweightedDist G g i with
    | top => exact absurd hd hreach
    | coe d =>
      obtain ⟨_, j₀, hopt₀, _⟩ := exists_optimalUnweightedSuccessor G hne hd
      obtain ⟨hadj₀, hne₀, _⟩ := (isOptimalUnweightedSuccessor_iff G g i j₀).mp hopt₀
      exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj₀, hne₀⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun u => rDist (paperAdjMatrix G) γ g u) hS
  obtain ⟨_, hadj, hne_j⟩ := Finset.mem_filter.mp hj
  refine ⟨j, (isRDistOptimalSuccessor_iff G γ g i j).mpr ⟨hadj, hne_j, fun j' hadj' hne' => ?_⟩⟩
  exact hmin j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj', hne'⟩)

/-- **Global accuracy implies local correctness (`main.tex:352`)**: if `⌈R_{ij}(γ)⌉ = D_{ij}` for
all reachable pairs, then greedy descent on `R_{gj}(γ)` chooses an exact shortest-path successor
for every reachable `(i, g)` with `i ≠ g`. -/
theorem isLocallyCorrectUnweighted_of_isGloballyCorrectUnweighted [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hglob : IsGloballyCorrectUnweighted G γ) :
    IsLocallyCorrectUnweighted G γ := by
  rw [isLocallyCorrectUnweighted_iff]
  intro g i hne hreach j hj_rdist
  cases hd : unweightedDist G g i with
  | top => exact absurd hd hreach
  | coe d =>
    obtain ⟨_, j₀, hopt₀, hdj₀⟩ := exists_optimalUnweightedSuccessor G hne hd
    obtain ⟨hadj₀, hne₀, hmin₀⟩ := (isOptimalUnweightedSuccessor_iff G g i j₀).mp hopt₀
    obtain ⟨hadj, hne_j, hrmin⟩ := (isRDistOptimalSuccessor_iff G γ g i j).mp hj_rdist
    have hr_le : rDist (paperAdjMatrix G) γ g j ≤ rDist (paperAdjMatrix G) γ g j₀ :=
      hrmin j₀ hadj₀ hne₀
    cases hdj : unweightedDist G g j with
    | top => exact absurd hdj hne_j
    | coe dj =>
      have hceil_j0 : ⌈rDist (paperAdjMatrix G) γ g j₀⌉ = ((d - 1 : ℕ) : ℤ) := by
        rw [← roundedRDist_eq_ceil]
        exact (isGloballyCorrectUnweighted_iff G γ).mp hglob g j₀ (d - 1) hdj₀
      have hceil_j : ⌈rDist (paperAdjMatrix G) γ g j⌉ = (dj : ℤ) := by
        rw [← roundedRDist_eq_ceil]
        exact (isGloballyCorrectUnweighted_iff G γ).mp hglob g j dj hdj
      rw [Int.ceil_eq_iff] at hceil_j0 hceil_j
      have hdj_le : dj ≤ d - 1 := by
        by_contra hgt
        have hlt : (d - 1 : ℕ) < dj := Nat.lt_of_not_le hgt
        have hcast : ((d - 1 : ℕ) : ℝ) ≤ (dj : ℝ) - 1 := by
          have : (d - 1 : ℕ) + 1 ≤ dj := hlt
          have hreal : ((d - 1 : ℕ) : ℝ) + 1 ≤ (dj : ℝ) := by exact_mod_cast this
          linarith
        have hlt_r : rDist (paperAdjMatrix G) γ g j₀ < rDist (paperAdjMatrix G) γ g j := by
          have h1 : rDist (paperAdjMatrix G) γ g j₀ ≤ ((d - 1 : ℕ) : ℝ) := by
            simpa using hceil_j0.2
          have h2 : (dj : ℝ) - 1 < rDist (paperAdjMatrix G) γ g j := by
            simpa using hceil_j.1
          linarith
        linarith
      rw [isOptimalUnweightedSuccessor_iff]
      refine ⟨hadj, hne_j, fun j' hadj' => ?_⟩
      calc unweightedDist G g j = (dj : WithTop ℕ) := hdj
        _ ≤ ((d - 1 : ℕ) : WithTop ℕ) := WithTop.coe_le_coe.mpr hdj_le
        _ = unweightedDist G g j₀ := hdj₀.symm
        _ ≤ unweightedDist G g j' := hmin₀ j' hadj'

/-! ### 3. Local vs. global correctness separation on the `2 × 2` grid `C_4` (Section 3.2) -/

/-- The `2 × 2` Cartesian grid graph (`C_4`: `0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`), matching the grid graph family
of Section 3.2 and Figure 1B/G (`main.tex:354`). -/
def gridTwoByTwoDigraph : Digraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val

instance instDecidableRelGridTwoByTwo : DecidableRel gridTwoByTwoDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val))

private lemma paperAdjMatrix_gridTwoByTwo_apply (i j : Fin 4) :
    paperAdjMatrix gridTwoByTwoDigraph i j =
      if (j.val + 1) % 4 = i.val ∨ (i.val + 1) % 4 = j.val then 1 else 0 := by
  rw [paperAdjMatrix_apply]
  rfl

private lemma gridTwoByTwo_maxOutDeg : maxOutDeg gridTwoByTwoDigraph = 2 := by
  have hle : maxOutDeg gridTwoByTwoDigraph ≤ 2 := by
    rw [maxOutDeg_eq_sup]
    refine Finset.sup_le fun v _ => ?_
    fin_cases v <;> decide
  have hge : 2 ≤ maxOutDeg gridTwoByTwoDigraph := by
    have h0 := outDeg_le_maxOutDeg gridTwoByTwoDigraph 0
    have hc : (Finset.univ.filter fun w => gridTwoByTwoDigraph.Adj 0 w).card = 2 := by decide
    omega
  omega

/-- Exact algebraic relation `A ^ 3 = 4 • A` for the `2 × 2` grid `C_4`. -/
private lemma gridTwoByTwo_adj_cube :
    paperAdjMatrix gridTwoByTwoDigraph ^ 3 = (4 : ℝ) • paperAdjMatrix gridTwoByTwoDigraph := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four, paperAdjMatrix_gridTwoByTwo_apply] <;>
    norm_num

/-- Exact spectral radius `λ_max = 2` and critical gain `γ_c = 1 / 2` for the `2 × 2` grid `C_4`. -/
theorem gridTwoByTwo_perronRoot_and_criticalGain :
    Matrix.perronRoot (paperAdjMatrix gridTwoByTwoDigraph) = 2 ∧
      criticalGain (paperAdjMatrix gridTwoByTwoDigraph) = 1 / 2 := by
  set A := paperAdjMatrix gridTwoByTwoDigraph
  have hle : Matrix.perronRoot A ≤ 2 := by
    have h := perronRoot_paperAdjMatrix_le_maxOutDeg gridTwoByTwoDigraph
    rw [gridTwoByTwo_maxOutDeg] at h
    exact_mod_cast h
  have hge : (2 : ℝ) ≤ Matrix.perronRoot A := by
    have hAv : (2 : ℝ) • (fun _ : Fin 4 => (1 : ℝ)) ≤ A *ᵥ (fun _ : Fin 4 => (1 : ℝ)) := by
      intro i
      fin_cases i <;>
        (simp only [A, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one,
          Fin.sum_univ_four, paperAdjMatrix_gridTwoByTwo_apply]; norm_num)
    have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec
      (paperAdjMatrix_nonneg gridTwoByTwoDigraph)
      (y := fun _ : Fin 4 => (1 : ℝ)) (fun _ => by norm_num)
      (fun h0 => by have := congrFun h0 0; norm_num at this) hAv
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspec
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hspec
  have hρ : Matrix.perronRoot A = 2 := le_antisymm hle hge
  refine ⟨hρ, ?_⟩
  rw [criticalGain_eq_inv_perronRoot, hρ]
  norm_num

/-- Closed-form exact resolvent of the `2 × 2` grid `C_4` for every subcritical `γ ∈ (0, 1 / 2)`. -/
theorem gridTwoByTwo_resolvent_closed_form {γ : ℝ} (hγ0 : 0 < γ) (hγ_lt : γ < 1 / 2) :
    let A := paperAdjMatrix gridTwoByTwoDigraph
    IsUnit (1 - γ • A) ∧
      resolventMatrix A γ =
        1 + (γ / (1 - 4 * γ ^ 2)) • A + (γ ^ 2 / (1 - 4 * γ ^ 2)) • A ^ 2 := by
  intro A
  have hden : 1 - 4 * γ ^ 2 ≠ 0 := by nlinarith
  let c₁ : ℝ := γ / (1 - 4 * γ ^ 2)
  let c₂ : ℝ := γ ^ 2 / (1 - 4 * γ ^ 2)
  let B : Matrix (Fin 4) (Fin 4) ℝ := 1 + c₁ • A + c₂ • A ^ 2
  have hcube : A ^ 3 = (4 : ℝ) • A := gridTwoByTwo_adj_cube
  have hcoeff1 : c₁ - γ - 4 * (γ * c₂) = 0 := by
    apply mul_right_cancel₀ hden
    dsimp [c₁, c₂]
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hden, mul_assoc, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  have hcoeff2 : c₂ - γ * c₁ = 0 := by
    apply mul_right_cancel₀ hden
    dsimp [c₁, c₂]
    rw [sub_mul, div_mul_cancel₀ _ hden, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  have hA2 : A * A = A ^ 2 := (pow_two A).symm
  have hA3 : A * A ^ 2 = A ^ 3 := (pow_succ' A 2).symm
  have hA3' : A ^ 2 * A = A ^ 3 := (pow_succ A 2).symm
  have hmul : (1 - γ • A) * B = 1 := by
    have hexp : (1 - γ • A) * B =
        1 + (c₁ - γ - 4 * (γ * c₂)) • A + (c₂ - γ * c₁) • A ^ 2 := by
      dsimp [B]
      rw [sub_mul, one_mul, mul_add, mul_add, mul_one, smul_mul_assoc, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, hA2, hA3, hcube, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero, add_zero]
  have hmul' : B * (1 - γ • A) = 1 := by
    have hcomm : (1 - γ • A) * B = B * (1 - γ • A) := by
      dsimp [B]
      rw [sub_mul, mul_sub, one_mul, mul_one, mul_add, mul_add, add_mul, add_mul,
        one_mul, mul_one, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hA2, hA3, hA3']
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rwa [← hcomm]
  refine ⟨⟨⟨1 - γ • A, B, hmul, hmul'⟩, rfl⟩, ?_⟩
  rw [resolventMatrix_eq_inv]
  exact Matrix.inv_eq_right_inv hmul

private lemma gridTwoByTwo_dist_one {u v : Fin 4}
    (h1 : (paperAdjMatrix gridTwoByTwoDigraph ^ 1) u v = 1) (hne : v ≠ u) :
    unweightedDist gridTwoByTwoDigraph u v = ((1 : ℕ) : WithTop ℕ) := by
  rw [unweightedDist_eq_coe_iff]
  refine ⟨?_, fun k hk => ?_⟩
  · have hwc : (walkCount gridTwoByTwoDigraph 1 u v : ℝ) = 1 := by
      rw [← paperAdjMatrix_pow_apply, h1]
    have hwc' : walkCount gridTwoByTwoDigraph 1 u v = 1 := by exact_mod_cast hwc
    omega
  · have hk0 : k = 0 := by omega
    subst hk0
    simp [walkCount_zero, hne]

private lemma gridTwoByTwo_dist_two {u v : Fin 4}
    (h2 : (paperAdjMatrix gridTwoByTwoDigraph ^ 2) u v = 2)
    (h1 : (paperAdjMatrix gridTwoByTwoDigraph ^ 1) u v = 0) (hne : v ≠ u) :
    unweightedDist gridTwoByTwoDigraph u v = ((2 : ℕ) : WithTop ℕ) := by
  rw [unweightedDist_eq_coe_iff]
  refine ⟨?_, fun k hk => ?_⟩
  · have hwc : (walkCount gridTwoByTwoDigraph 2 u v : ℝ) = 2 := by
      rw [← paperAdjMatrix_pow_apply, h2]
    have hwc' : walkCount gridTwoByTwoDigraph 2 u v = 2 := by exact_mod_cast hwc
    omega
  · interval_cases k
    · simp [walkCount_zero, hne]
    · have hwc : (walkCount gridTwoByTwoDigraph 1 u v : ℝ) = 0 := by
        rw [← paperAdjMatrix_pow_apply, h1]
      exact_mod_cast hwc

/-- Exact shortest-path distance table for the `2 × 2` grid `C_4`. -/
private lemma gridTwoByTwo_dist_eq (i j : Fin 4) :
    unweightedDist gridTwoByTwoDigraph i j =
      if i = j then (0 : WithTop ℕ)
      else if (j.val + 1) % 4 = i.val ∨ (i.val + 1) % 4 = j.val then (1 : WithTop ℕ)
      else (2 : WithTop ℕ) := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk.injEq, ↓reduceIte, Nat.zero_add, Nat.mod_succ,
      zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_one, or_self, or_true, true_or, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff]
  all_goals
    first
    | exact unweightedDist_self gridTwoByTwoDigraph _
    | (apply gridTwoByTwo_dist_one
       · simp [pow_one, paperAdjMatrix_gridTwoByTwo_apply]
       · decide)
    | (apply gridTwoByTwo_dist_two
       · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_four,
           paperAdjMatrix_gridTwoByTwo_apply]; norm_num
       · simp [pow_one, paperAdjMatrix_gridTwoByTwo_apply]
       · decide)

/-- **Strict separation of local vs. global correctness on the `2 × 2` grid `C_4` (Section 3.2,
Figure 1B/G, `main.tex:352-356`)**:
1. For EVERY subcritical `γ ∈ (0, 1 / 2)`, `R(γ)` is 100% locally correct across `C_4`;
2. At `γ = 2 / 5 ∈ (0, 1 / 2)`, `R(γ)` is NOT globally accurate (`⌈R_{2,0}(2/5)⌉ ≠ D_{2,0} = 2`). -/
theorem gridTwoByTwo_locallyCorrect_and_not_globallyCorrect :
    (∀ γ ∈ Set.Ioo (0 : ℝ) (1 / 2), IsLocallyCorrectUnweighted gridTwoByTwoDigraph γ) ∧
      ¬ IsGloballyCorrectUnweighted gridTwoByTwoDigraph (2 / 5) := by
  have hY_vals : ∀ γ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i j : Fin 4,
      resolventMatrix (paperAdjMatrix gridTwoByTwoDigraph) γ i j =
        if i = j then (1 - 2 * γ ^ 2) / (1 - 4 * γ ^ 2)
        else if (j.val + 1) % 4 = i.val ∨ (i.val + 1) % 4 = j.val then γ / (1 - 4 * γ ^ 2)
        else 2 * γ ^ 2 / (1 - 4 * γ ^ 2) := by
    intro γ ⟨hγ0, hγ_lt⟩ i j
    have hcf := (gridTwoByTwo_resolvent_closed_form hγ0 hγ_lt).2
    have hA2_vals : ∀ u v : Fin 4, (paperAdjMatrix gridTwoByTwoDigraph ^ 2) u v =
        if u = v then 2
        else if (v.val + 1) % 4 = u.val ∨ (u.val + 1) % 4 = v.val then 0
        else 2 := by
      intro u v
      fin_cases u <;> fin_cases v <;>
        (simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_four,
          paperAdjMatrix_gridTwoByTwo_apply]; norm_num)
    have hinv : (1 - γ ^ 2 * 4 : ℝ)⁻¹ * (1 - γ ^ 2 * 4) = 1 :=
      inv_mul_cancel₀ (by nlinarith)
    ring_nf at hinv
    rw [hcf, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      paperAdjMatrix_gridTwoByTwo_apply, hA2_vals, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hne_adj : ¬((i.val + 1) % 4 = i.val ∨ (i.val + 1) % 4 = i.val) := by omega
      simp only [↓reduceIte, hne_adj, one_apply_eq, mul_zero, add_zero]
      ring_nf
      linarith
    · simp only [hij, ↓reduceIte, one_apply_ne hij, zero_add]
      by_cases hadj : (j.val + 1) % 4 = i.val ∨ (i.val + 1) % 4 = j.val
      · simp only [hadj, ↓reduceIte, mul_one, mul_zero, add_zero]
      · simp only [hadj, ↓reduceIte, mul_zero, zero_add]
        ring
  constructor
  · intro γ ⟨hγ0, hγ_lt⟩
    have hden_pos : 0 < 1 - 4 * γ ^ 2 := by nlinarith
    have hγ1 : γ < 1 := by linarith
    have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
    have hy2_pos : 0 < 2 * γ ^ 2 / (1 - 4 * γ ^ 2) := by positivity
    have hy1_gt_y2 : 2 * γ ^ 2 / (1 - 4 * γ ^ 2) < γ / (1 - 4 * γ ^ 2) :=
      div_lt_div_of_pos_right (by nlinarith) hden_pos
    have hy0_gt_y1 : γ / (1 - 4 * γ ^ 2) < (1 - 2 * γ ^ 2) / (1 - 4 * γ ^ 2) :=
      div_lt_div_of_pos_right (by nlinarith) hden_pos
    have hmono : ∀ g u v : Fin 4,
        unweightedDist gridTwoByTwoDigraph g u < unweightedDist gridTwoByTwoDigraph g v →
          rDist (paperAdjMatrix gridTwoByTwoDigraph) γ g u <
            rDist (paperAdjMatrix gridTwoByTwoDigraph) γ g v := by
      intro g u v hlt
      rw [rDist_eq_div_log, rDist_eq_div_log]
      have hYv_lt_Yu :
          resolventMatrix (paperAdjMatrix gridTwoByTwoDigraph) γ g v <
            resolventMatrix (paperAdjMatrix gridTwoByTwoDigraph) γ g u ∧
          0 < resolventMatrix (paperAdjMatrix gridTwoByTwoDigraph) γ g v := by
        rw [hY_vals γ ⟨hγ0, hγ_lt⟩ g u, hY_vals γ ⟨hγ0, hγ_lt⟩ g v]
        rw [gridTwoByTwo_dist_eq g u, gridTwoByTwo_dist_eq g v] at hlt
        split_ifs at hlt ⊢
        all_goals
          first
          | exact absurd hlt (lt_irrefl _)
          | exact absurd hlt (not_lt_of_ge (by decide : (0 : WithTop ℕ) ≤ 1))
          | exact absurd hlt (not_lt_of_ge (by decide : (0 : WithTop ℕ) ≤ 2))
          | exact absurd hlt (not_lt_of_ge (by decide : (1 : WithTop ℕ) ≤ 2))
          | exact ⟨hy0_gt_y1, hy2_pos.trans hy1_gt_y2⟩
          | exact ⟨hy1_gt_y2.trans hy0_gt_y1, hy2_pos⟩
          | exact ⟨hy1_gt_y2, hy2_pos⟩
      have hlog_lt := Real.log_lt_log hYv_lt_Yu.2 hYv_lt_Yu.1
      have hmul := mul_lt_mul_of_neg_right hlog_lt (inv_lt_zero.mpr hlogγ_neg)
      simpa [div_eq_mul_inv] using hmul
    rw [isLocallyCorrectUnweighted_iff]
    intro g i hne _ j hj
    obtain ⟨hadj, hne_j, hrmin⟩ := (isRDistOptimalSuccessor_iff gridTwoByTwoDigraph γ g i j).mp hj
    rw [isOptimalUnweightedSuccessor_iff]
    refine ⟨hadj, hne_j, fun j' hadj' => ?_⟩
    by_contra hgt
    have hlt : unweightedDist gridTwoByTwoDigraph g j' < unweightedDist gridTwoByTwoDigraph g j :=
      lt_of_not_ge hgt
    have hne_j' : unweightedDist gridTwoByTwoDigraph g j' ≠ ⊤ := by
      rw [gridTwoByTwo_dist_eq]
      split_ifs <;> exact WithTop.coe_ne_top
    have hr_lt := hmono g j' j hlt
    have hr_le := hrmin j' hadj' hne_j'
    linarith
  · intro hglob
    have hdist20 : unweightedDist gridTwoByTwoDigraph 2 0 = ((2 : ℕ) : WithTop ℕ) := by
      rw [gridTwoByTwo_dist_eq]
      decide
    have hceil := (isGloballyCorrectUnweighted_iff gridTwoByTwoDigraph (2 / 5)).mp hglob 2 0 2
      hdist20
    rw [roundedRDist_eq_ceil, Int.ceil_eq_iff, rDist_eq_div_log] at hceil
    have hY20 : resolventMatrix (paperAdjMatrix gridTwoByTwoDigraph) (2 / 5) 2 0 = 8 / 9 := by
      rw [hY_vals (2 / 5) (by constructor <;> norm_num) 2 0]
      norm_num
    rw [hY20] at hceil
    have hlog_neg : Real.log (2 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h1 : ((2 : ℤ) : ℝ) - 1 < Real.log (8 / 9 : ℝ) / Real.log (2 / 5 : ℝ) := hceil.1
    have hgt1 : (1 : ℝ) < Real.log (8 / 9 : ℝ) / Real.log (2 / 5 : ℝ) := by
      norm_num at h1; exact h1
    rw [lt_div_iff_of_neg hlog_neg, one_mul] at hgt1
    have hlt_val : (8 / 9 : ℝ) < 2 / 5 :=
      (Real.log_lt_log_iff (by norm_num) (by norm_num)).mp hgt1
    norm_num at hlt_val

/-! ### 4. Weighted greedy descent and local correctness (Section 3.3, `main.tex:365-369`) -/

/-- Existence of an exact weighted shortest-path successor for a positive-real-weighted digraph. -/
theorem exists_optimalWeightedSuccessor [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W)
    {g i : V} {d : ℝ} (hne : i ≠ g) (hd : realDist W g i = (d : WithTop ℝ)) :
    ∃ j : V, IsOptimalWeightedSuccessor W g i j ∧ W j i + realDist W g j = realDist W g i := by
  have hsd := isShortestDistances_real hW i g
  have hbell : ∀ j' : V, realDist W g i ≤ W j' i + realDist W g j' := by
    intro j'
    cases hdj' : realDist W g j' with
    | top => rw [WithTop.add_top]; exact le_top
    | coe d' =>
      have hpow_ne : ((1 + realTropMatrix W) ^ (Fintype.card V - 1)) j' g ≠ 0 := by
        intro h0
        have htop : realDist W g j' = ⊤ := by
          rw [realDist_eq_untrop, h0, MinTropical.untrop_zero]
        rw [hdj'] at htop
        exact WithTop.coe_ne_top htop
      rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
          (realTropMatrix W) (Fintype.card V - 1) j' g with h0 | ⟨l', _, hl'last, hw'⟩
      · exact absurd h0 hpow_ne
      · have hwt' : realWalkWeight W j' l' = realDist W g j' := by
          rw [realWalkWeight_eq_untrop, hw', ← realDist_eq_untrop]
        have hle := hsd.1 ⟨j' :: l', by rw [List.getLastD_cons, hl'last], rfl⟩
        rw [Matrix.of_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
          ← realWalkWeight_eq_untrop, realWalkWeight_cons, hwt', hdj'] at hle
        exact hle
  have hpow_ne : ((1 + realTropMatrix W) ^ (Fintype.card V - 1)) i g ≠ 0 := by
    intro h0
    have htop : realDist W g i = ⊤ := by
      rw [realDist_eq_untrop, h0, MinTropical.untrop_zero]
    rw [hd] at htop
    exact WithTop.coe_ne_top htop
  rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
      (realTropMatrix W) (Fintype.card V - 1) i g with h0 | ⟨l, _, hlast, hw⟩
  · exact absurd h0 hpow_ne
  · cases l with
    | nil =>
      simp only [List.getLastD_nil] at hlast
      exact absurd hlast hne
    | cons j l' =>
      have hwt : realWalkWeight W i (j :: l') = realDist W g i := by
        rw [realWalkWeight_eq_untrop, hw, ← realDist_eq_untrop]
      rw [realWalkWeight_cons] at hwt
      have hle_j : realDist W g j ≤ realWalkWeight W j l' := by
        have hsdj := isShortestDistances_real hW j g
        have h := hsdj.1 ⟨l', by rwa [List.getLastD_cons] at hlast, rfl⟩
        rw [Matrix.of_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
          ← realWalkWeight_eq_untrop] at h
        exact h
      have hsum_eq : W j i + realDist W g j = realDist W g i :=
        le_antisymm ((add_le_add_right hle_j (W j i)).trans_eq hwt) (hbell j)
      have hne_both : W j i ≠ ⊤ ∧ realDist W g j ≠ ⊤ := by
        rw [← WithTop.add_ne_top, hsum_eq, hd]
        exact WithTop.coe_ne_top
      refine ⟨j, ?_, hsum_eq⟩
      rw [isOptimalWeightedSuccessor_iff]
      exact ⟨hne_both.1, hne_both.2, fun j' _ => hsum_eq.symm ▸ hbell j'⟩

/-- **Weighted local correctness for positive real weights (Section 3.3, `main.tex:365-369`)**:
for every finite directed graph with positive real edge weights `W`, there exists `γ₀ > 0` such
that for every `γ ∈ (0, γ₀)`:
1. `1 - X(γ)` is invertible;
2. `R(γ)` strictly preserves all distance orderings among reachable pairs;
3. greedy descent minimizing `W_{ji} + R_{gj}(γ)` over reachable successors selects an exact
   shortest-path successor for every reachable `(i, g)` with `i ≠ g`. -/
theorem exists_gamma_locallyCorrect_realWeighted [Fintype V] [DecidableEq V]
    {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀,
      IsUnit (1 - realWeightStepMatrix W γ) ∧
      (∀ i₁ j₁ i₂ j₂ : V, realDist W i₁ j₁ ≠ ⊤ → realDist W i₂ j₂ ≠ ⊤ →
        realDist W i₁ j₁ < realDist W i₂ j₂ →
          weightedRDist (realWeightStepMatrix W γ) γ i₁ j₁ <
            weightedRDist (realWeightStepMatrix W γ) γ i₂ j₂) ∧
      (∀ g i : V, i ≠ g → realDist W g i ≠ ⊤ →
        ∀ j : V, IsWeightedRDistOptimalSuccessor W γ g i j →
          IsOptimalWeightedSuccessor W g i j) := by
  classical
  obtain ⟨wmin, hwmin0, hwmin⟩ := exists_pos_lower_bound_edgeWeight hW
  have hrpow_wmin_zero : Tendsto (fun γ : ℝ => γ ^ wmin) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun γ : ℝ => γ ^ wmin) 0 :=
      (Real.continuous_rpow_const hwmin0.le).continuousAt
    simpa [Real.zero_rpow hwmin0.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  -- Property 1: eventually `1 - X(γ)` is a unit.
  have hev_unit : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), IsUnit (1 - realWeightStepMatrix W γ) := by
    have hlt1 : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), γ < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    have hΔ : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
        (maxOutDeg (realSupportDigraph W) : ℝ) * γ ^ wmin < 1 := by
      have hlim : Tendsto (fun γ : ℝ => (maxOutDeg (realSupportDigraph W) : ℝ) * γ ^ wmin)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hrpow_wmin_zero.const_mul (maxOutDeg (realSupportDigraph W) : ℝ)
      exact hlim.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt1, hΔ] with γ (hγ0 : 0 < γ) hγ1 hγΔ
    exact (realResolvent_hasSum_walks W hwmin hγ0 hγ1 hγΔ).1
  -- Property 2: eventually strict distance orderings are preserved for each quadruple.
  have hev_ord : ∀ p : (V × V) × (V × V), ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      realDist W p.1.1 p.1.2 ≠ ⊤ → realDist W p.2.1 p.2.2 ≠ ⊤ →
        realDist W p.1.1 p.1.2 < realDist W p.2.1 p.2.2 →
          weightedRDist (realWeightStepMatrix W γ) γ p.1.1 p.1.2 <
            weightedRDist (realWeightStepMatrix W γ) γ p.2.1 p.2.2 := by
    intro ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    cases h1 : realDist W i₁ j₁ with
    | top => exact Eventually.of_forall fun _ hne => absurd rfl hne
    | coe d₁ =>
      cases h2 : realDist W i₂ j₂ with
      | top => exact Eventually.of_forall fun _ _ hne => absurd rfl hne
      | coe d₂ =>
        by_cases hlt : d₁ < d₂
        · have hlim₁ := tendsto_weightedRDist_zero hW h1
          have hlim₂ := tendsto_weightedRDist_zero hW h2
          have hdiff : Tendsto (fun γ : ℝ =>
              weightedRDist (realWeightStepMatrix W γ) γ i₂ j₂ -
                weightedRDist (realWeightStepMatrix W γ) γ i₁ j₁)
              (𝓝[>] (0 : ℝ)) (𝓝 (d₂ - d₁)) := hlim₂.sub hlim₁
          have hpos := hdiff.eventually (lt_mem_nhds (sub_pos.mpr hlt))
          filter_upwards [hpos] with γ hγ _ _ _
          linarith
        · exact Eventually.of_forall fun _ _ _ h => absurd (WithTop.coe_lt_coe.mp h) hlt
  -- Property 3: eventually weighted edge+distance strict comparisons are preserved.
  have hev_step : ∀ q : (V × V) × (V × V), ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ w₁ w₂ : ℝ, W q.2.1 q.1.2 = (w₁ : WithTop ℝ) → W q.2.2 q.1.2 = (w₂ : WithTop ℝ) →
        realDist W q.1.1 q.2.1 ≠ ⊤ → realDist W q.1.1 q.2.2 ≠ ⊤ →
        W q.2.1 q.1.2 + realDist W q.1.1 q.2.1 < W q.2.2 q.1.2 + realDist W q.1.1 q.2.2 →
          w₁ + weightedRDist (realWeightStepMatrix W γ) γ q.1.1 q.2.1 <
            w₂ + weightedRDist (realWeightStepMatrix W γ) γ q.1.1 q.2.2 := by
    intro ⟨⟨g, i⟩, ⟨j₁, j₂⟩⟩
    cases hw1 : W j₁ i with
    | top =>
      exact Eventually.of_forall fun _ _ _ h => absurd h WithTop.top_ne_coe
    | coe w₁₀ =>
      cases hw2 : W j₂ i with
      | top =>
        exact Eventually.of_forall fun _ _ _ _ h => absurd h WithTop.top_ne_coe
      | coe w₂₀ =>
        cases hd1 : realDist W g j₁ with
        | top => exact Eventually.of_forall fun _ _ _ _ _ hne => absurd rfl hne
        | coe d₁ =>
          cases hd2 : realDist W g j₂ with
          | top => exact Eventually.of_forall fun _ _ _ _ _ _ hne => absurd rfl hne
          | coe d₂ =>
            by_cases hlt : w₁₀ + d₁ < w₂₀ + d₂
            · have hlim₁ := tendsto_weightedRDist_zero hW hd1
              have hlim₂ := tendsto_weightedRDist_zero hW hd2
              have hdiff : Tendsto (fun γ : ℝ =>
                  (w₂₀ + weightedRDist (realWeightStepMatrix W γ) γ g j₂) -
                    (w₁₀ + weightedRDist (realWeightStepMatrix W γ) γ g j₁))
                  (𝓝[>] (0 : ℝ)) (𝓝 ((w₂₀ + d₂) - (w₁₀ + d₁))) :=
                (tendsto_const_nhds.add hlim₂).sub (tendsto_const_nhds.add hlim₁)
              have hpos := hdiff.eventually (lt_mem_nhds (sub_pos.mpr hlt))
              filter_upwards [hpos] with γ hγ w₁ w₂ h1e h2e _ _ _
              have heq1 : w₁ = w₁₀ := WithTop.coe_injective h1e.symm
              have heq2 : w₂ = w₂₀ := WithTop.coe_injective h2e.symm
              subst heq1; subst heq2
              linarith
            · refine Eventually.of_forall fun _ w₁ w₂ _ _ _ _ h => ?_
              rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at h
              exact absurd h hlt
  have hall_ev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      IsUnit (1 - realWeightStepMatrix W γ) ∧
      (∀ i₁ j₁ i₂ j₂ : V, realDist W i₁ j₁ ≠ ⊤ → realDist W i₂ j₂ ≠ ⊤ →
        realDist W i₁ j₁ < realDist W i₂ j₂ →
          weightedRDist (realWeightStepMatrix W γ) γ i₁ j₁ <
            weightedRDist (realWeightStepMatrix W γ) γ i₂ j₂) ∧
      (∀ g i j₁ j₂ : V, ∀ w₁ w₂ : ℝ,
        W j₁ i = (w₁ : WithTop ℝ) → W j₂ i = (w₂ : WithTop ℝ) →
        realDist W g j₁ ≠ ⊤ → realDist W g j₂ ≠ ⊤ →
        W j₁ i + realDist W g j₁ < W j₂ i + realDist W g j₂ →
          w₁ + weightedRDist (realWeightStepMatrix W γ) γ g j₁ <
            w₂ + weightedRDist (realWeightStepMatrix W γ) γ g j₂) := by
    have hord_all := eventually_all.mpr hev_ord
    have hstep_all := eventually_all.mpr hev_step
    filter_upwards [hev_unit, hord_all, hstep_all] with γ hu ho hs
    exact ⟨hu, fun i₁ j₁ i₂ j₂ => ho ((i₁, j₁), (i₂, j₂)),
      fun g i j₁ j₂ => hs ((g, i), (j₁, j₂))⟩
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall_ev
  refine ⟨γ₀, hγ₀_pos, fun γ hγ => ?_⟩
  obtain ⟨hunit, hord, hstep_pres⟩ := hγ₀ hγ
  refine ⟨hunit, hord, ?_⟩
  intro g i hne hreach j hj_opt
  obtain ⟨wj, hWj, hne_j, hrmin⟩ := (isWeightedRDistOptimalSuccessor_iff W γ g i j).mp hj_opt
  rw [isOptimalWeightedSuccessor_iff]
  refine ⟨by rw [hWj]; exact WithTop.coe_ne_top, hne_j, fun j' hWj' => ?_⟩
  cases hdj' : realDist W g j' with
  | top => rw [WithTop.add_top]; exact le_top
  | coe d' =>
    lift W j' i to ℝ using hWj' with wj' hwj'
    by_contra hgt
    have hlt : W j' i + realDist W g j' < W j i + realDist W g j := by
      rw [← hwj', hdj']
      exact lt_of_not_ge hgt
    have hstrict := hstep_pres g i j' j wj' wj hwj'.symm hWj
      (by rw [hdj']; exact WithTop.coe_ne_top) hne_j hlt
    have hle := hrmin j' wj' hwj'.symm (by rw [hdj']; exact WithTop.coe_ne_top)
    linarith

/-! ### 5. Analog recurrent linear neural network (Section 5, `main.tex:396-442`) -/

/-- Resolvent scaling identity (`main.tex:195,416`): for `γ ≠ 0` and invertible `1 - γ A`,
`γ⁻¹ I - A` is invertible and `(γ⁻¹ I - A)⁻¹ = γ (1 - γ A)⁻¹`. -/
theorem inv_inv_smul_one_sub_eq [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {γ : ℝ} (hγ : γ ≠ 0) (hunit : IsUnit (1 - γ • A)) :
    IsUnit (γ⁻¹ • (1 : Matrix V V ℝ) - A) ∧
      (γ⁻¹ • (1 : Matrix V V ℝ) - A)⁻¹ = γ • resolventMatrix A γ := by
  have hfac : γ⁻¹ • (1 : Matrix V V ℝ) - A = γ⁻¹ • (1 - γ • A) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hγ, one_smul]
  have hmul_r : (1 - γ • A) * (1 - γ • A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - γ • A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hmul_l : (1 - γ • A)⁻¹ * (1 - γ • A) = 1 :=
    Matrix.nonsing_inv_mul (1 - γ • A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hprod_r : (γ⁻¹ • (1 : Matrix V V ℝ) - A) * (γ • resolventMatrix A γ) = 1 := by
    rw [hfac, resolventMatrix_eq_inv, smul_mul_smul_comm, inv_mul_cancel₀ hγ, one_smul, hmul_r]
  have hprod_l : (γ • resolventMatrix A γ) * (γ⁻¹ • (1 : Matrix V V ℝ) - A) = 1 := by
    rw [hfac, resolventMatrix_eq_inv, smul_mul_smul_comm, mul_inv_cancel₀ hγ, one_smul, hmul_l]
  exact ⟨⟨⟨γ⁻¹ • 1 - A, γ • resolventMatrix A γ, hprod_r, hprod_l⟩, rfl⟩,
    Matrix.inv_eq_right_inv hprod_r⟩

/-- **Exact solution of the recurrent linear analog circuit (Eqs. `eq:network-output`,
`eq:network-input`, `eq:network-solution`, `main.tex:403,410,416`)**: for `γ ≠ 0` and invertible
`1 - γ A`, the steady-state equations `v = γ w` and `w = u + A v` hold if and only if
`v = (γ⁻¹ I - A)⁻¹ u` and `w = (1 - γ A)⁻¹ u`. -/
theorem analogNetworkEq_iff_solution [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {γ : ℝ} (hγ : γ ≠ 0) (hunit : IsUnit (1 - γ • A))
    (u v w : V → ℝ) :
    AnalogNetworkEq A γ u v w ↔
      v = (γ⁻¹ • (1 : Matrix V V ℝ) - A)⁻¹ *ᵥ u ∧ w = resolventMatrix A γ *ᵥ u := by
  have hmul_r : (1 - γ • A) * resolventMatrix A γ = 1 := by
    rw [resolventMatrix_eq_inv]
    exact Matrix.mul_nonsing_inv (1 - γ • A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hmul_l : resolventMatrix A γ * (1 - γ • A) = 1 := by
    rw [resolventMatrix_eq_inv]
    exact Matrix.nonsing_inv_mul (1 - γ • A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hinv_eq := (inv_inv_smul_one_sub_eq A hγ hunit).2
  rw [analogNetworkEq_iff]
  constructor
  · rintro ⟨hv, hw⟩
    have hsys : (1 - γ • A) *ᵥ w = u := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_smul, ← hv, hw]
      abel
    have hw_sol : w = resolventMatrix A γ *ᵥ u := by
      calc w = 1 *ᵥ w := (one_mulVec w).symm
        _ = (resolventMatrix A γ * (1 - γ • A)) *ᵥ w := by rw [hmul_l]
        _ = resolventMatrix A γ *ᵥ ((1 - γ • A) *ᵥ w) := (mulVec_mulVec _ _ _).symm
        _ = resolventMatrix A γ *ᵥ u := by rw [hsys]
    refine ⟨?_, hw_sol⟩
    rw [hv, hw_sol, hinv_eq, smul_mulVec]
  · rintro ⟨hv, hw⟩
    refine ⟨?_, ?_⟩
    · rw [hv, hw, hinv_eq, smul_mulVec]
    · have hsys : (1 - γ • A) *ᵥ w = u := by
        rw [hw, mulVec_mulVec, hmul_r, one_mulVec]
      rw [sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_smul] at hsys
      have hv_eq : v = γ • w := by rw [hv, hw, hinv_eq, smul_mulVec]
      rw [← hv_eq] at hsys
      exact eq_add_of_sub_eq hsys

/-- **Unit-impulse response of the analog network (`main.tex:422-433`)**: driving node `s` with
unit input `u = e_s` produces output `v_i = γ · Y_{is}(γ)`, and for every node `i` reachable from
`s`, `v_i = γ^{1 + R_{is}(γ)}`. -/
theorem analogNetwork_unitImpulse_eq_rpow_rDist [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1)
    (s : V) {v w : V → ℝ}
    (hnet : AnalogNetworkEq (paperAdjMatrix G) γ (Pi.single s (1 : ℝ)) v w) :
    (∀ i : V, v i = γ * resolventMatrix (paperAdjMatrix G) γ i s) ∧
      (∀ i : V, unweightedDist G i s ≠ ⊤ →
        0 < resolventMatrix (paperAdjMatrix G) γ i s ∧
          v i = γ ^ (1 + rDist (paperAdjMatrix G) γ i s)) := by
  have hunit := (resolventMatrix_hasSum_of_mul_perronRoot_lt_one (paperAdjMatrix G) hγ0.le hbound).1
  obtain ⟨hv_sol, _⟩ := (analogNetworkEq_iff_solution (paperAdjMatrix G) hγ0.ne' hunit _ _ _).mp
    hnet
  have hv_apply : ∀ i : V, v i = γ * resolventMatrix (paperAdjMatrix G) γ i s := by
    intro i
    rw [hv_sol, (inv_inv_smul_one_sub_eq (paperAdjMatrix G) hγ0.ne' hunit).2, smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨hv_apply, fun i hreach => ?_⟩
  cases hd : unweightedDist G i s with
  | top => exact absurd hd hreach
  | coe d =>
    have hsum := resolventMatrix_apply_hasSum_walkCount G hγ0.le hbound i s
    have hpos_d : 0 < walkCount G d i s := ((unweightedDist_eq_coe_iff G i s d).mp hd).1
    have hY_ge : (walkCount G d i s : ℝ) * γ ^ d ≤ resolventMatrix (paperAdjMatrix G) γ i s := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum d fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le k)
    have hY_pos : 0 < resolventMatrix (paperAdjMatrix G) γ i s :=
      lt_of_lt_of_le (mul_pos (by exact_mod_cast hpos_d) (pow_pos hγ0 d)) hY_ge
    refine ⟨hY_pos, ?_⟩
    have hlogγ_ne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
    rw [hv_apply i, Real.rpow_add hγ0, Real.rpow_one, rDist_eq_div_log,
      Real.rpow_def_of_pos hγ0, mul_div_cancel₀ _ hlogγ_ne, Real.exp_log hY_pos]

/-- **Strict antitonicity / neural winner-take-all equivalence (`main.tex:435-437`)**: for
`0 < γ < 1` below the critical gain, the goal output `v_g^{(s)}` under unit drive at `s` is a
strictly decreasing function of `R_{gs}(γ)`. Thus maximizing goal output over successors of the
current node is equivalent to minimizing R-distance (Eq. `eq:descent`). -/
theorem analogNetwork_output_strictAnti_rDist [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1)
    {g s₁ s₂ : V} (hreach₁ : unweightedDist G g s₁ ≠ ⊤) (hreach₂ : unweightedDist G g s₂ ≠ ⊤)
    {v₁ w₁ v₂ w₂ : V → ℝ}
    (hnet₁ : AnalogNetworkEq (paperAdjMatrix G) γ (Pi.single s₁ (1 : ℝ)) v₁ w₁)
    (hnet₂ : AnalogNetworkEq (paperAdjMatrix G) γ (Pi.single s₂ (1 : ℝ)) v₂ w₂) :
    (v₂ g < v₁ g ↔ rDist (paperAdjMatrix G) γ g s₁ < rDist (paperAdjMatrix G) γ g s₂) ∧
      (v₂ g ≤ v₁ g ↔ rDist (paperAdjMatrix G) γ g s₁ ≤ rDist (paperAdjMatrix G) γ g s₂) := by
  have hv₁ := ((analogNetwork_unitImpulse_eq_rpow_rDist G hγ0 hγ1 hbound s₁ hnet₁).2 g hreach₁).2
  have hv₂ := ((analogNetwork_unitImpulse_eq_rpow_rDist G hγ0 hγ1 hbound s₂ hnet₂).2 g hreach₂).2
  rw [hv₁, hv₂]
  constructor
  · rw [Real.rpow_lt_rpow_left_iff_of_base_lt_one hγ0 hγ1]
    constructor <;> intro h <;> linarith
  · rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hγ0 hγ1]
    constructor <;> intro h <;> linarith

/-! ### 6. Resolvent-based total communicability (Section 6.1, `main.tex:453-466`) -/

/-- Exact R-distance representation of resolvent-based total communicability (`main.tex:456,462`):
`C_r(A, γ) = ∑_{(i,j) reachable} γ^{R_{ij}(γ)}`. -/
theorem totalCommunicability_eq_sum_rpow_rDist [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1) :
    totalCommunicability (paperAdjMatrix G) γ =
      ∑ i : V, ∑ j : V,
        if unweightedDist G i j ≠ ⊤ then γ ^ rDist (paperAdjMatrix G) γ i j else 0 := by
  rw [totalCommunicability_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases hd : unweightedDist G i j with
  | top =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top G hγ0.le hbound hd
  | coe d =>
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte]
    have hsum := resolventMatrix_apply_hasSum_walkCount G hγ0.le hbound i j
    have hpos_d : 0 < walkCount G d i j := ((unweightedDist_eq_coe_iff G i j d).mp hd).1
    have hY_ge : (walkCount G d i j : ℝ) * γ ^ d ≤ resolventMatrix (paperAdjMatrix G) γ i j := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.le_tsum d fun k _ =>
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le k)
    have hY_pos : 0 < resolventMatrix (paperAdjMatrix G) γ i j :=
      lt_of_lt_of_le (mul_pos (by exact_mod_cast hpos_d) (pow_pos hγ0 d)) hY_ge
    have hlogγ_ne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
    rw [rDist_eq_div_log, Real.rpow_def_of_pos hγ0, mul_div_cancel₀ _ hlogγ_ne,
      Real.exp_log hY_pos]

/-- Total communicability bracket in the global-accuracy regime (`main.tex:459-463`):
`∑_{(i,j) reachable} γ^{D_{ij}} ≤ C_r(A, γ) < ∑_{(i,j) reachable} γ^{D_{ij} - 1}` (strict upper
bound whenever `V` is nonempty). -/
theorem totalCommunicability_brackets_of_bound [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_bound :
      γ * ((maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G + (maxOutDeg G : ℝ)) < 1) :
    (∑ i : V, ∑ j : V,
        if unweightedDist G i j ≠ ⊤ then
          γ ^ (((unweightedDist G i j).untopD (0 : ℕ) : ℕ) : ℤ)
        else 0) ≤
      totalCommunicability (paperAdjMatrix G) γ ∧
    totalCommunicability (paperAdjMatrix G) γ <
      ∑ i : V, ∑ j : V,
        if unweightedDist G i j ≠ ⊤ then
          γ ^ ((((unweightedDist G i j).untopD (0 : ℕ) : ℕ) : ℤ) - 1)
        else 0 := by
  have hbr := (resolventMatrix_brackets_of_bound G hγ0 hγ_bound).2
  have hρ_bound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1 := by
    have hle := perronRoot_paperAdjMatrix_le_maxOutDeg G
    rcases Nat.eq_zero_or_pos (maxOutDeg G) with hΔ0 | hΔpos
    · rw [hΔ0] at hle
      have h0 : Matrix.perronRoot (paperAdjMatrix G) = 0 :=
        le_antisymm (by simpa using hle) (Matrix.perronRoot_nonneg _)
      rw [h0]; norm_num
    · have hΔ1 : (1 : ℝ) ≤ (maxOutDeg G : ℝ) := by exact_mod_cast hΔpos
      have hpow1 : (1 : ℝ) ≤ (maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G := one_le_pow₀ hΔ1
      nlinarith
  rw [totalCommunicability_eq_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    cases hd : unweightedDist G i j with
    | top =>
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rw [resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top G hγ0.le hρ_bound hd]
    | coe d =>
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte]
      exact (hbr i j d hd).1
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => ?_)
      ⟨v₀, Finset.mem_univ v₀, Finset.sum_lt_sum (fun j _ => ?_)
        ⟨v₀, Finset.mem_univ v₀, ?_⟩⟩
    · cases hd : unweightedDist G i j with
      | top =>
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rw [resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top G hγ0.le hρ_bound hd]
      | coe d =>
        simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte]
        exact (hbr i j d hd).2.1.le
    · cases hd : unweightedDist G v₀ j with
      | top =>
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rw [resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top G hγ0.le hρ_bound hd]
      | coe d =>
        simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte]
        exact (hbr v₀ j d hd).2.1.le
    · have hd0 : unweightedDist G v₀ v₀ = WithTop.some 0 := unweightedDist_self G v₀
      rw [hd0]
      simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte]
      exact (hbr v₀ v₀ 0 hd0).2.1

/-- Exact communicability formula `C_r(A, γ) = ∑_{(i,j) reachable} γ^{D_{ij}}` (`main.tex:462`)
on graphs where every reachable pair has a unique walk (e.g., directed trees and forests). -/
theorem totalCommunicability_eq_sum_pow_dist_of_unique_walks [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1)
    (huniq : ∀ i j : V, ∀ d : ℕ, unweightedDist G i j = (d : WithTop ℕ) →
      walkCount G d i j = 1 ∧ ∀ k ≠ d, walkCount G k i j = 0) :
    totalCommunicability (paperAdjMatrix G) γ =
      ∑ i : V, ∑ j : V,
        if unweightedDist G i j ≠ ⊤ then γ ^ (unweightedDist G i j).untopD 0 else 0 := by
  rw [totalCommunicability_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases hd : unweightedDist G i j with
  | top =>
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top G hγ0.le hbound hd
  | coe d =>
    simp only [ne_eq, WithTop.coe_ne_top, not_false_eq_true, ↓reduceIte]
    obtain ⟨hone, hother⟩ := huniq i j d hd
    exact (rDist_eq_unweightedDist_of_unique_walk G hγ0 hγ1 hbound hone hother).1

/-! ### 7. Unconditional non-degenerate joint-hypothesis witnesses -/

/-- **Unconditional non-degenerate witness for unweighted, local, global, and analog-circuit
theorems**: on the 4-vertex cyclic `2 × 2` grid `C_4` (`λ_max = 2`, `γ_c = 1/2`) at `γ = 1/10`,
all main hypotheses hold simultaneously: subcriticality, invertibility, global R-distance recovery,
local greedy-descent correctness, and exact analog unit-impulse response. -/
theorem witness_unweighted_and_analog_nonvacuous :
    let G := gridTwoByTwoDigraph
    let A := paperAdjMatrix G
    let γ : ℝ := 1 / 10
    0 < γ ∧ γ < criticalGain A ∧
      IsUnit (1 - γ • A) ∧
      IsGloballyCorrectUnweighted G γ ∧
      IsLocallyCorrectUnweighted G γ ∧
      ∃ v w : Fin 4 → ℝ,
        AnalogNetworkEq A γ (Pi.single (0 : Fin 4) (1 : ℝ)) v w ∧
        v 2 = γ ^ (1 + rDist A γ 2 0) := by
  intro G A γ
  obtain ⟨hρ, hγc⟩ := gridTwoByTwo_perronRoot_and_criticalGain
  have hγ0 : 0 < γ := by norm_num [γ]
  have hγ_lt : γ < 1 / 2 := by norm_num [γ]
  have hΔ : maxOutDeg G = 2 := gridTwoByTwo_maxOutDeg
  have hDmax : maxFiniteUnweightedDist G ≤ 2 := by
    rw [maxFiniteUnweightedDist_eq_sup]
    refine Finset.sup_le fun p _ => ?_
    rw [gridTwoByTwo_dist_eq]
    split_ifs <;> decide
  have hbound : γ * ((maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G + (maxOutDeg G : ℝ)) < 1 := by
    rw [hΔ]
    have hpow : (2 : ℝ) ^ maxFiniteUnweightedDist G ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_right₀ (by norm_num) hDmax
    dsimp [γ]
    norm_num at hpow ⊢
    linarith
  obtain ⟨hunit, hbr⟩ := resolventMatrix_brackets_of_bound G hγ0 hbound
  have hglob : IsGloballyCorrectUnweighted G γ :=
    (isGloballyCorrectUnweighted_iff G γ).mpr fun i j d hd => (hbr i j d hd).2.2
  have hloc : IsLocallyCorrectUnweighted G γ :=
    isLocallyCorrectUnweighted_of_isGloballyCorrectUnweighted G hglob
  refine ⟨hγ0, by rw [hγc]; exact hγ_lt, hunit, hglob, hloc, ?_⟩
  let w : Fin 4 → ℝ := resolventMatrix A γ *ᵥ Pi.single (0 : Fin 4) (1 : ℝ)
  let v : Fin 4 → ℝ := (γ⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - A)⁻¹ *ᵥ Pi.single (0 : Fin 4) (1 : ℝ)
  have hnet : AnalogNetworkEq A γ (Pi.single (0 : Fin 4) (1 : ℝ)) v w :=
    (analogNetworkEq_iff_solution A hγ0.ne' hunit _ v w).mpr ⟨rfl, rfl⟩
  have hreach20 : unweightedDist G 2 0 ≠ ⊤ := by
    rw [gridTwoByTwo_dist_eq]
    decide
  have hρ_bound : γ * Matrix.perronRoot A < 1 := by
    rw [hρ]; dsimp [γ]; norm_num
  have hv2 := ((analogNetwork_unitImpulse_eq_rpow_rDist G hγ0 (by norm_num [γ]) hρ_bound 0 hnet).2
    2 hreach20).2
  exact ⟨v, w, hnet, hv2⟩

/-- Concrete 3-vertex cyclic directed graph with non-integer positive real edge weights:
`0 → 1` (`3/2`), `1 → 2` (`5/2`), `0 → 2` (`7/2`), `2 → 0` (`4/3`). -/
noncomputable def sampleRealWeightedMatrix : Matrix (Fin 3) (Fin 3) (WithTop ℝ) :=
  Matrix.of fun i j =>
    if j = 0 ∧ i = 1 then ((3 / 2 : ℝ) : WithTop ℝ)
    else if j = 1 ∧ i = 2 then ((5 / 2 : ℝ) : WithTop ℝ)
    else if j = 0 ∧ i = 2 then ((7 / 2 : ℝ) : WithTop ℝ)
    else if j = 2 ∧ i = 0 then ((4 / 3 : ℝ) : WithTop ℝ)
    else ⊤

/-- **Unconditional non-degenerate witness for positive-real-weighted limit and local-correctness
theorems**: `sampleRealWeightedMatrix` is a cyclic 3-vertex digraph with non-integer positive real
edge weights satisfying `IsPosRealWeight`, `realDist W 2 0 = 7 / 2`, and `R_{2,0}(γ) → 7 / 2` as
`γ → 0⁺`, together with an explicit local-correctness gain interval. -/
theorem witness_realWeighted_nonvacuous :
    let W := sampleRealWeightedMatrix
    IsPosRealWeight W ∧
      realDist W 2 0 = ((7 / 2 : ℝ) : WithTop ℝ) ∧
      Tendsto (fun γ : ℝ => weightedRDist (realWeightStepMatrix W γ) γ 2 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (7 / 2 : ℝ)) ∧
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀,
        IsUnit (1 - realWeightStepMatrix W γ) ∧
        ∀ j : Fin 3, IsWeightedRDistOptimalSuccessor W γ 2 0 j →
          IsOptimalWeightedSuccessor W 2 0 j := by
  intro W
  have hW : IsPosRealWeight W := by
    rw [isPosRealWeight_iff]
    intro i j w hw
    simp only [W, sampleRealWeightedMatrix, Matrix.of_apply] at hw
    split_ifs at hw
    · have : (3 / 2 : ℝ) = w := WithTop.coe_injective hw; linarith
    · have : (5 / 2 : ℝ) = w := WithTop.coe_injective hw; linarith
    · have : (7 / 2 : ℝ) = w := WithTop.coe_injective hw; linarith
    · have : (4 / 3 : ℝ) = w := WithTop.coe_injective hw; linarith
    · exact absurd hw WithTop.top_ne_coe
  have hdist20 : realDist W 2 0 = ((7 / 2 : ℝ) : WithTop ℝ) := by
    have hsd := isShortestDistances_real hW 0 2
    have hle : realDist W 2 0 ≤ ((7 / 2 : ℝ) : WithTop ℝ) := by
      have h := hsd.1 ⟨[2], rfl, rfl⟩
      rw [Matrix.of_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_trop,
        ← realWalkWeight_eq_untrop, realWalkWeight_cons, realWalkWeight_nil, add_zero] at h
      simpa [W, sampleRealWeightedMatrix] using h
    have hge : ((7 / 2 : ℝ) : WithTop ℝ) ≤ realDist W 2 0 := by
      have hpow_ne : ((1 + realTropMatrix W) ^ (Fintype.card (Fin 3) - 1)) 0 2 ≠ 0 := by
        intro h0
        have htop : realDist W 2 0 = ⊤ := by
          rw [realDist_eq_untrop, h0, MinTropical.untrop_zero]
        rw [htop] at hle
        exact not_le_of_gt (WithTop.coe_lt_top (7 / 2 : ℝ)) hle
      rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
          (realTropMatrix W) (Fintype.card (Fin 3) - 1) 0 2 with h0 | ⟨l, hlen, hlast, hw⟩
      · exact absurd h0 hpow_ne
      · have hwt : realWalkWeight W 0 l = realDist W 2 0 := by
          rw [realWalkWeight_eq_untrop, hw, ← realDist_eq_untrop]
        rw [← hwt]
        have hlen2 : l.length ≤ 2 := by simpa using hlen
        match l with
        | [] => simp at hlast
        | [a] =>
          simp only [List.getLastD_cons, List.getLastD_nil] at hlast
          subst hlast
          rw [realWalkWeight_cons, realWalkWeight_nil, add_zero]
          simp [W, sampleRealWeightedMatrix]
        | [a, b] =>
          simp only [List.getLastD_cons, List.getLastD_nil] at hlast
          subst hlast
          rw [realWalkWeight_cons, realWalkWeight_cons, realWalkWeight_nil, add_zero]
          fin_cases a
          · simp [W, sampleRealWeightedMatrix]
          · simp only [W, sampleRealWeightedMatrix, Matrix.of_apply, Fin.mk_one, Fin.isValue,
              and_true, Fin.reduceEq, and_false, ↓reduceIte]
            rw [← WithTop.coe_add, WithTop.coe_le_coe]
            norm_num
          · simp [W, sampleRealWeightedMatrix]
        | _ :: _ :: _ :: _ => simp at hlen2
    exact le_antisymm hle hge
  obtain ⟨γ₀, hγ₀_pos, hloc⟩ := exists_gamma_locallyCorrect_realWeighted hW
  refine ⟨hW, hdist20, tendsto_weightedRDist_zero hW hdist20, γ₀, hγ₀_pos, fun γ hγ => ?_⟩
  obtain ⟨hunit, _, hopt⟩ := hloc γ hγ
  exact ⟨hunit, hopt 2 0 (by decide) (by rw [hdist20]; exact WithTop.coe_ne_top)⟩

end Papers.arxiv_2308_07403
