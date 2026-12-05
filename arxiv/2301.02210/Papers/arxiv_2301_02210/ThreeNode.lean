module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2301_02210.Defs
public import Papers.arxiv_2301_02210.SpreadMetrics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Neighborhoods

/-!
# Three-Node Counterexample and Opinion Width Expansion Witnesses

This module formalizes the three-node triangle counterexample and opinion-width expansion
phenomena from Sections 3–4 of Claudia Kann and Michelle Feng, *A Repulsive Bounded-Confidence Model
of Opinion Dynamics in Polarized Communities* (`arXiv:2301.02210v1`):

1. **Three-node signed triangle (`threeNodeTriangle`)**: central node `1` attracts both outer nodes
   `0` and `2`, while `0` and `2` repel each other.
2. **Non-convergence of naive unscaled updates (`threeNode_naive_not_convergent`)**: under
   `naiveRepulsiveTrajectory` from `![-2/5, 0, 2/5]` at `c = 1`, the outer nodes oscillate
   persistently between `[1/4, 1/3)` and `[1/2, 2/3)` and fail to converge to any limit.
3. **One-step stabilization of distance-scaled updates**: from `![-2/5, 0, 2/5]` at `c = 1`,
   `repulsiveTrajectory` stabilizes in one step at `![-1/3, 0, 1/3]`, where all pairs remain
   within confidence `< 1` yet pairwise distinct (`threeNode_scaled_converges_one_step`,
   `threeNode_scaled_tendsto`, `threeNode_scaled_limit_within_confidence_and_distinct`).
4. **Opinion width expansion witnesses**: explicit trajectories on `threeNodeTriangle`
   (`threeNode_width_expansion`, expanding span `1/5 < 2/3`) and on
   `SignedOpinionNetwork.completeRepulsive (Fin 2)` (`twoNode_completeRepulsive_width_expansion`,
   expanding span `1/2 < 1`).

## Main declarations

- `Papers.arxiv_2301_02210.threeNodeTriangle`,
  `Papers.arxiv_2301_02210.threeNodeTriangle_attractive_adj`,
  `Papers.arxiv_2301_02210.threeNodeTriangle_repulsive_adj`.
- `Papers.arxiv_2301_02210.threeNode_naive_not_convergent`.
- `Papers.arxiv_2301_02210.threeNode_scaled_converges_one_step`,
  `Papers.arxiv_2301_02210.threeNode_scaled_tendsto`,
  `Papers.arxiv_2301_02210.threeNode_scaled_limit_within_confidence_and_distinct`.
- `Papers.arxiv_2301_02210.threeNode_width_expansion`,
  `Papers.arxiv_2301_02210.twoNode_completeRepulsive_width_expansion`.

## Source correspondence

`ex_article.tex`:
- Section 3 (, lines 136–155, ,
  ): `threeNodeTriangle`, `threeNode_naive_not_convergent`,
  `threeNode_scaled_converges_one_step`, `threeNode_scaled_tendsto`,
  `threeNode_scaled_limit_within_confidence_and_distinct`, `threeNode_width_expansion`,
  `twoNode_completeRepulsive_width_expansion`.
- Section 4 (, Proposition 1, lines 163–195):
  `twoNode_completeRepulsive_width_expansion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02210

/-! ### 1. Three-node signed triangle network -/

section ThreeNodeTriangle

/-- Three-node signed triangle on `Fin 3`: central node `1` attracts both `0` and `2`, while
outer nodes `0` and `2` repel each other. -/
def threeNodeTriangle : SignedOpinionNetwork (Fin 3) where
  attractive :=
    { Adj := fun i j ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
  repulsive :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
      symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ }
  disjoint := SimpleGraph.disjoint_left.mpr fun i j ha hr ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Attractive adjacency characterization for `threeNodeTriangle`: `0 ~ 1` and `1 ~ 2`. -/
@[simp]
theorem threeNodeTriangle_attractive_adj (i j : Fin 3) :
    threeNodeTriangle.attractive.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  unfold threeNodeTriangle
  rfl

/-- Repulsive adjacency characterization for `threeNodeTriangle`: `0 ~ 2`. -/
@[simp]
theorem threeNodeTriangle_repulsive_adj (i j : Fin 3) :
    threeNodeTriangle.repulsive.Adj i j ↔ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  unfold threeNodeTriangle
  rfl

private lemma threeNodeTriangle_adjEntry_01 : threeNodeTriangle.adjEntry 0 1 = 1 :=
  SignedOpinionNetwork.adjEntry_of_attractive_adj (by simp)

private lemma threeNodeTriangle_adjEntry_10 : threeNodeTriangle.adjEntry 1 0 = 1 :=
  SignedOpinionNetwork.adjEntry_of_attractive_adj (by simp)

private lemma threeNodeTriangle_adjEntry_12 : threeNodeTriangle.adjEntry 1 2 = 1 :=
  SignedOpinionNetwork.adjEntry_of_attractive_adj (by simp)

private lemma threeNodeTriangle_adjEntry_21 : threeNodeTriangle.adjEntry 2 1 = 1 :=
  SignedOpinionNetwork.adjEntry_of_attractive_adj (by simp)

private lemma threeNodeTriangle_adjEntry_02 : threeNodeTriangle.adjEntry 0 2 = -1 :=
  SignedOpinionNetwork.adjEntry_of_repulsive_adj (by simp)

private lemma threeNodeTriangle_adjEntry_20 : threeNodeTriangle.adjEntry 2 0 = -1 :=
  SignedOpinionNetwork.adjEntry_of_repulsive_adj (by simp)

end ThreeNodeTriangle

/-! ### 2. Non-convergence of naive unscaled updates -/

section NaiveDivergence

private lemma threeNodeTriangle_naiveStep_sym_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    naiveRepulsiveStep threeNodeTriangle 1 ![-a, 0, a] = ![-(4 / 3 * a), 0, 4 / 3 * a] := by
  have ha_lt : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have h2a_lt : |a + a| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hn2a_lt : |-a - a| < 1 := by
    rw [show (-a : ℝ) - a = -(a + a) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  funext i
  rw [naiveRepulsiveStep_def, repulsiveDenom_def]
  fin_cases i
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_01, threeNodeTriangle_adjEntry_02,
      ha_lt, h2a_lt]
    ring
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_10, threeNodeTriangle_adjEntry_12,
      ha_lt]
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_20, threeNodeTriangle_adjEntry_21,
      ha_lt, hn2a_lt]
    ring

private lemma threeNodeTriangle_naiveStep_sym_ge {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a < 1) :
    naiveRepulsiveStep threeNodeTriangle 1 ![-a, 0, a] = ![-(a / 2), 0, a / 2] := by
  have ha_lt : |a| < 1 := by rw [abs_of_pos (by linarith : 0 < a)]; linarith
  have h2a_nlt : ¬|a + a| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hn2a_nlt : ¬|-a - a| < 1 := by
    rw [show (-a : ℝ) - a = -(a + a) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  funext i
  rw [naiveRepulsiveStep_def, repulsiveDenom_def]
  fin_cases i
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_01, ha_lt, h2a_nlt]
    ring
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_10, threeNodeTriangle_adjEntry_12,
      ha_lt]
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_21, ha_lt, hn2a_nlt]
    ring

private noncomputable def naiveAmp : ℕ → ℝ
  | 0 => 2 / 5
  | t + 1 => if naiveAmp t < 1 / 2 then 4 / 3 * naiveAmp t else naiveAmp t / 2

private lemma naiveAmp_succ (t : ℕ) :
    naiveAmp (t + 1) = if naiveAmp t < 1 / 2 then 4 / 3 * naiveAmp t else naiveAmp t / 2 := rfl

private lemma naiveAmp_bounds (t : ℕ) : 1 / 4 ≤ naiveAmp t ∧ naiveAmp t < 2 / 3 := by
  induction t with
  | zero =>
    unfold naiveAmp
    norm_num
  | succ t ih =>
    obtain ⟨hlo, hhi⟩ := ih
    rw [naiveAmp_succ]
    split_ifs with hlt
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

private lemma naiveRepulsiveTrajectory_eq_naiveAmp (t : ℕ) :
    naiveRepulsiveTrajectory threeNodeTriangle 1 ![-2 / 5, 0, 2 / 5] t =
      ![-(naiveAmp t), 0, naiveAmp t] := by
  induction t with
  | zero =>
    rw [naiveRepulsiveTrajectory_zero]
    unfold naiveAmp
    norm_num
  | succ t ih =>
    rw [naiveRepulsiveTrajectory_succ, ih, naiveAmp_succ]
    obtain ⟨hlo, hhi⟩ := naiveAmp_bounds t
    split_ifs with hlt
    · exact threeNodeTriangle_naiveStep_sym_lt (by linarith) hlt
    · exact threeNodeTriangle_naiveStep_sym_ge (not_lt.mp hlt) (by linarith)

private lemma exists_ge_naiveAmp_ge_half (N : ℕ) : ∃ k : ℕ, N ≤ k ∧ 1 / 2 ≤ naiveAmp k := by
  by_cases h0 : 1 / 2 ≤ naiveAmp N
  · exact ⟨N, le_rfl, h0⟩
  by_cases h1 : 1 / 2 ≤ naiveAmp (N + 1)
  · exact ⟨N + 1, by omega, h1⟩
  by_cases h2 : 1 / 2 ≤ naiveAmp (N + 2)
  · exact ⟨N + 2, by omega, h2⟩
  refine ⟨N + 3, by omega, ?_⟩
  have hlt0 : naiveAmp N < 1 / 2 := not_le.mp h0
  have hlt1 : naiveAmp (N + 1) < 1 / 2 := not_le.mp h1
  have hlt2 : naiveAmp (N + 2) < 1 / 2 := not_le.mp h2
  have hs1 : naiveAmp (N + 1) = 4 / 3 * naiveAmp N := by
    rw [naiveAmp_succ]
    split_ifs
    rfl
  have hs2 : naiveAmp (N + 2) = 4 / 3 * naiveAmp (N + 1) := by
    rw [naiveAmp_succ]
    split_ifs
    rfl
  have hs3 : naiveAmp (N + 3) = 4 / 3 * naiveAmp (N + 2) := by
    rw [naiveAmp_succ]
    split_ifs
    rfl
  have hlo : 1 / 4 ≤ naiveAmp N := (naiveAmp_bounds N).1
  linarith

/-- On `threeNodeTriangle` with confidence bound `c = 1`, the naive unscaled update rule starting
at `![-2 / 5, 0, 2 / 5]` fails to converge to any opinion vector `l : Fin 3 → ℝ`: the outer nodes
repeatedly overshoot the confidence threshold `1` and snap back below `1 / 3`. -/
theorem threeNode_naive_not_convergent (l : Fin 3 → ℝ) :
    ¬Filter.Tendsto (naiveRepulsiveTrajectory threeNodeTriangle 1 ![-2 / 5, 0, 2 / 5])
      Filter.atTop (nhds l) := by
  intro ht
  have ht2 : Filter.Tendsto (fun t ↦ naiveAmp t) Filter.atTop (nhds (l 2)) := by
    have hpi := (tendsto_pi_nhds.mp ht) 2
    refine hpi.congr fun t ↦ ?_
    rw [naiveRepulsiveTrajectory_eq_naiveAmp t]
    rfl
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht2) (1 / 12) (by norm_num)
  obtain ⟨k, hkN, hge⟩ := exists_ge_naiveAmp_ge_half N
  have hk1 : naiveAmp (k + 1) < 1 / 3 := by
    have hhi : naiveAmp k < 2 / 3 := (naiveAmp_bounds k).2
    have heq : naiveAmp (k + 1) = naiveAmp k / 2 := by
      rw [naiveAmp_succ]
      split_ifs <;> first | rfl | linarith
    linarith
  have d1 : |naiveAmp k - l 2| < 1 / 12 := by
    simpa [Real.dist_eq] using hN k hkN
  have d2 : |naiveAmp (k + 1) - l 2| < 1 / 12 := by
    simpa [Real.dist_eq] using hN (k + 1) (by omega)
  have hb1 := abs_lt.mp d1
  have hb2 := abs_lt.mp d2
  linarith

end NaiveDivergence

/-! ### 3. Distance-scaled convergence and width expansion witnesses -/

section ScaledConvergenceAndWidth

private lemma threeNodeTriangle_repulsiveStep_sym (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    repulsiveStep threeNodeTriangle 1 ![-a, 0, a] = ![-1 / 3, 0, 1 / 3] := by
  have ha_lt : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have h2a_lt : |a + a| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have hn2a_lt : |-a - a| < 1 := by
    rw [show (-a : ℝ) - a = -(a + a) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hsf01 : scaledForce threeNodeTriangle 1 ![-a, 0, a] 0 1 = a := by
    rw [scaledForce_eq_sub_of_nonneg (by rw [threeNodeTriangle_adjEntry_01]; omega)]
    simp
  have hsf02 : scaledForce threeNodeTriangle 1 ![-a, 0, a] 0 2 = 1 - 2 * a := by
    rw [scaledForce_eq_of_repulsive_lt (by simp) (by simp; linarith)]
    have hpos : 0 ≤ 1 - |(![-a, 0, a] : Fin 3 → ℝ) 2 - ![-a, 0, a] 0| := by
      simp [show a - -a = 2 * a by ring, abs_of_pos (by linarith : 0 < 2 * a)]
      linarith
    rw [abs_of_nonneg hpos]
    simp [show a - -a = 2 * a by ring, abs_of_pos (by linarith : 0 < 2 * a)]
  have hsf10 : scaledForce threeNodeTriangle 1 ![-a, 0, a] 1 0 = -a := by
    rw [scaledForce_eq_sub_of_nonneg (by rw [threeNodeTriangle_adjEntry_10]; omega)]
    simp
  have hsf12 : scaledForce threeNodeTriangle 1 ![-a, 0, a] 1 2 = a := by
    rw [scaledForce_eq_sub_of_nonneg (by rw [threeNodeTriangle_adjEntry_12]; omega)]
    simp
  have hsf20 : scaledForce threeNodeTriangle 1 ![-a, 0, a] 2 0 = -(1 - 2 * a) := by
    rw [scaledForce_eq_of_repulsive_gt (by simp) (by simp; linarith)]
    have hpos : 0 ≤ 1 - |(![-a, 0, a] : Fin 3 → ℝ) 0 - ![-a, 0, a] 2| := by
      simp [show -a - a = -(2 * a) by ring, abs_neg, abs_of_pos (by linarith : 0 < 2 * a)]
      linarith
    rw [abs_of_nonneg hpos]
    simp [show -a - a = -(2 * a) by ring, abs_neg, abs_of_pos (by linarith : 0 < 2 * a)]
  have hsf21 : scaledForce threeNodeTriangle 1 ![-a, 0, a] 2 1 = -a := by
    rw [scaledForce_eq_sub_of_nonneg (by rw [threeNodeTriangle_adjEntry_21]; omega)]
    simp
  funext i
  rw [repulsiveStep_def, repulsiveDenom_def]
  fin_cases i
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_01, threeNodeTriangle_adjEntry_02,
      ha_lt, h2a_lt, hsf01, hsf02]
    ring
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_10, threeNodeTriangle_adjEntry_12,
      ha_lt, hsf10, hsf12]
  · simp [Fin.sum_univ_three, threeNodeTriangle_adjEntry_20, threeNodeTriangle_adjEntry_21,
      ha_lt, hn2a_lt, hsf20, hsf21]
    ring

private lemma repulsiveTrajectory_one_step_fixed {V : Type*} [LinearOrder V] [Fintype V]
    {G : SignedOpinionNetwork V} {c : ℝ} {x₀ xStar : V → ℝ}
    (h1 : repulsiveStep G c x₀ = xStar) (hfix : repulsiveStep G c xStar = xStar)
    {t : ℕ} (ht : 1 ≤ t) :
    repulsiveTrajectory G c x₀ t = xStar := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [repulsiveTrajectory_def, Function.iterate_succ_apply, h1, ← repulsiveTrajectory_def]
  exact repulsiveTrajectory_eq_const_of_fixed hfix k

/-- Under the distance-scaled update rule on `threeNodeTriangle` with confidence bound `c = 1`, the
trajectory starting from `![-2 / 5, 0, 2 / 5]` reaches and remains at `![-1 / 3, 0, 1 / 3]` for
all `t ≥ 1`. -/
theorem threeNode_scaled_converges_one_step (t : ℕ) (ht : 1 ≤ t) :
    repulsiveTrajectory threeNodeTriangle 1 ![-2 / 5, 0, 2 / 5] t = ![-1 / 3, 0, 1 / 3] := by
  have h1 : repulsiveStep threeNodeTriangle 1 ![-2 / 5, 0, 2 / 5] = ![-1 / 3, 0, 1 / 3] := by
    convert threeNodeTriangle_repulsiveStep_sym (2 / 5) (by norm_num) (by norm_num) using 2
    norm_num
  have hfix : repulsiveStep threeNodeTriangle 1 ![-1 / 3, 0, 1 / 3] = ![-1 / 3, 0, 1 / 3] := by
    convert threeNodeTriangle_repulsiveStep_sym (1 / 3) (by norm_num) (by norm_num) using 2
    norm_num
  exact repulsiveTrajectory_one_step_fixed h1 hfix ht

/-- The distance-scaled trajectory on `threeNodeTriangle` from `![-2 / 5, 0, 2 / 5]` at `c = 1`
converges to `![-1 / 3, 0, 1 / 3]`. -/
theorem threeNode_scaled_tendsto :
    Filter.Tendsto (repulsiveTrajectory threeNodeTriangle 1 ![-2 / 5, 0, 2 / 5])
      Filter.atTop (nhds ![-1 / 3, 0, 1 / 3]) :=
  tendsto_atTop_of_eventually_const threeNode_scaled_converges_one_step

/-- At the steady state `![-1 / 3, 0, 1 / 3]` of `threeNodeTriangle` at `c = 1`, every pair of
agents remains strictly within confidence (`|x i - x j| < 1`) while all three opinions stay
pairwise distinct. -/
theorem threeNode_scaled_limit_within_confidence_and_distinct :
    (∀ i j : Fin 3,
      |(![-1 / 3, 0, 1 / 3] : Fin 3 → ℝ) i - (![-1 / 3, 0, 1 / 3] : Fin 3 → ℝ) j| < 1) ∧
    Function.Injective (![-1 / 3, 0, 1 / 3] : Fin 3 → ℝ) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij

/-- Opinion width expansion on `threeNodeTriangle` (`ex_article.tex`, Section 3): starting from
`x₀ = ![-1 / 10, 0, 1 / 10]` at `c = 1`, `repulsiveTrajectory` stabilizes in one step at
`xT = ![-1 / 3, 0, 1 / 3]` with `opinionSpan x₀ < opinionSpan xT` (`1 / 5 < 2 / 3`). -/
theorem threeNode_width_expansion :
    (∀ t : ℕ, 1 ≤ t →
      repulsiveTrajectory threeNodeTriangle 1 ![-1 / 10, 0, 1 / 10] t = ![-1 / 3, 0, 1 / 3]) ∧
    opinionSpan (![-1 / 10, 0, 1 / 10] : Fin 3 → ℝ) <
      opinionSpan (![-1 / 3, 0, 1 / 3] : Fin 3 → ℝ) := by
  have h1 : repulsiveStep threeNodeTriangle 1 ![-1 / 10, 0, 1 / 10] = ![-1 / 3, 0, 1 / 3] := by
    convert threeNodeTriangle_repulsiveStep_sym (1 / 10) (by norm_num) (by norm_num) using 2
    norm_num
  have hfix : repulsiveStep threeNodeTriangle 1 ![-1 / 3, 0, 1 / 3] = ![-1 / 3, 0, 1 / 3] := by
    convert threeNodeTriangle_repulsiveStep_sym (1 / 3) (by norm_num) (by norm_num) using 2
    norm_num
  refine ⟨fun t ht ↦ repulsiveTrajectory_one_step_fixed h1 hfix ht, ?_⟩
  let x₀ : Fin 3 → ℝ := ![-1 / 10, 0, 1 / 10]
  let xT : Fin 3 → ℝ := ![-1 / 3, 0, 1 / 3]
  have hsup0 : Finset.univ.sup' Finset.univ_nonempty x₀ = 1 / 10 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [x₀])
      (calc (1 / 10 : ℝ) = x₀ 2 := by norm_num [x₀]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty x₀ :=
          Finset.le_sup' x₀ (Finset.mem_univ (2 : Fin 3)))
  have hinf0 : Finset.univ.inf' Finset.univ_nonempty x₀ = -1 / 10 :=
    le_antisymm
      (calc Finset.univ.inf' Finset.univ_nonempty x₀ ≤ x₀ 0 :=
          Finset.inf'_le x₀ (Finset.mem_univ (0 : Fin 3))
        _ = -1 / 10 := by norm_num [x₀])
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [x₀])
  have hsupT : Finset.univ.sup' Finset.univ_nonempty xT = 1 / 3 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [xT])
      (calc (1 / 3 : ℝ) = xT 2 := by norm_num [xT]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty xT :=
          Finset.le_sup' xT (Finset.mem_univ (2 : Fin 3)))
  have hinfT : Finset.univ.inf' Finset.univ_nonempty xT = -1 / 3 :=
    le_antisymm
      (calc Finset.univ.inf' Finset.univ_nonempty xT ≤ xT 0 :=
          Finset.inf'_le xT (Finset.mem_univ (0 : Fin 3))
        _ = -1 / 3 := by norm_num [xT])
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [xT])
  have hspan0 : opinionSpan x₀ = 1 / 5 := by
    rw [opinionSpan_def, hsup0, hinf0]; norm_num
  have hspanT : opinionSpan xT = 2 / 3 := by
    rw [opinionSpan_def, hsupT, hinfT]; norm_num
  change opinionSpan x₀ < opinionSpan xT
  linarith

/-- Two-node repulsive width expansion witness (`ex_article.tex`, Proposition 1 / Section 3): on
`SignedOpinionNetwork.completeRepulsive (Fin 2)` with `c = 1` and `x₀ = ![0, 1 / 2]`,
`repulsiveTrajectory` stabilizes in one step at `xT = ![-1 / 4, 3 / 4]` with
`opinionSpan x₀ < opinionSpan xT` (`1 / 2 < 1`). -/
theorem twoNode_completeRepulsive_width_expansion :
    (∀ t : ℕ, 1 ≤ t →
      repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive (Fin 2)) 1
        ![0, 1 / 2] t = ![-1 / 4, 3 / 4]) ∧
    opinionSpan (![0, 1 / 2] : Fin 2 → ℝ) < opinionSpan (![-1 / 4, 3 / 4] : Fin 2 → ℝ) := by
  have h1 :
      repulsiveStep (SignedOpinionNetwork.completeRepulsive (Fin 2)) 1 ![0, 1 / 2] =
        ![-1 / 4, 3 / 4] := by
    have hsf01 :
        scaledForce (SignedOpinionNetwork.completeRepulsive (Fin 2)) 1 ![0, 1 / 2] 0 1 =
          1 / 2 := by
      rw [scaledForce_eq_of_repulsive_lt (by simp) (by norm_num)]
      norm_num
    have hsf10 :
        scaledForce (SignedOpinionNetwork.completeRepulsive (Fin 2)) 1 ![0, 1 / 2] 1 0 =
          -(1 / 2) := by
      rw [scaledForce_eq_of_repulsive_gt (by simp) (by norm_num)]
      norm_num
    funext i
    rw [repulsiveStep_def, repulsiveDenom_def, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i
    · dsimp
      rw [scaledForce_self, hsf01]
      simp [SignedOpinionNetwork.adjEntry_completeRepulsive]
      split_ifs <;> norm_num at *
    · dsimp
      rw [scaledForce_self, hsf10]
      simp [SignedOpinionNetwork.adjEntry_completeRepulsive]
      split_ifs <;> norm_num at *
  have hfix :
      repulsiveStep (SignedOpinionNetwork.completeRepulsive (Fin 2)) 1 ![-1 / 4, 3 / 4] =
        ![-1 / 4, 3 / 4] := by
    funext i
    refine repulsiveStep_eq_self_of_forall fun j hji ↦ Or.inr ?_
    fin_cases i <;> fin_cases j <;> simp at hji ⊢ <;> norm_num
  refine ⟨fun t ht ↦ repulsiveTrajectory_one_step_fixed h1 hfix ht, ?_⟩
  let x₀ : Fin 2 → ℝ := ![0, 1 / 2]
  let xT : Fin 2 → ℝ := ![-1 / 4, 3 / 4]
  have hsup0 : Finset.univ.sup' Finset.univ_nonempty x₀ = 1 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [x₀])
      (calc (1 / 2 : ℝ) = x₀ 1 := by norm_num [x₀]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty x₀ :=
          Finset.le_sup' x₀ (Finset.mem_univ (1 : Fin 2)))
  have hinf0 : Finset.univ.inf' Finset.univ_nonempty x₀ = 0 :=
    le_antisymm
      (calc Finset.univ.inf' Finset.univ_nonempty x₀ ≤ x₀ 0 :=
          Finset.inf'_le x₀ (Finset.mem_univ (0 : Fin 2))
        _ = 0 := by norm_num [x₀])
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [x₀])
  have hsupT : Finset.univ.sup' Finset.univ_nonempty xT = 3 / 4 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [xT])
      (calc (3 / 4 : ℝ) = xT 1 := by norm_num [xT]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty xT :=
          Finset.le_sup' xT (Finset.mem_univ (1 : Fin 2)))
  have hinfT : Finset.univ.inf' Finset.univ_nonempty xT = -1 / 4 :=
    le_antisymm
      (calc Finset.univ.inf' Finset.univ_nonempty xT ≤ xT 0 :=
          Finset.inf'_le xT (Finset.mem_univ (0 : Fin 2))
        _ = -1 / 4 := by norm_num [xT])
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num [xT])
  have hspan0 : opinionSpan x₀ = 1 / 2 := by
    rw [opinionSpan_def, hsup0, hinf0]; norm_num
  have hspanT : opinionSpan xT = 1 := by
    rw [opinionSpan_def, hsupT, hinfT]; norm_num
  change opinionSpan x₀ < opinionSpan xT
  linarith

end ScaledConvergenceAndWidth

end Papers.arxiv_2301_02210
