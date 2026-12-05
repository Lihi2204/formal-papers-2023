module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kanti Bhunre, Tanmay Sen, Arijit
   Sarkar, "A Greedy Approach for Offering to Telecom Subscribers", arXiv:2308.12606 (v1),
   https://arxiv.org/abs/2308.12606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12606.Optimality
public import Papers.arxiv_2308_12606.Approximation

/-!
# Counterexamples & Intended-Domain Witnesses (`arXiv:2308.12606v1`)

This module provides explicit, self-contained counterexamples on finite subscriber/offer types
(`Fin 2`, `Fin 1`) satisfying all standing admissibility assumptions of Bhunre, Sen, and Sarkar
(`arXiv:2308.12606v1`), together with non-degenerate intended-domain witnesses confirming joint
satisfiability of the hypotheses in `greedy_optimal_uniform_offers` and
`marginalGreedy_half_approx`.

## Main declarations

- `complexity_loop_count_counterexample`: verifies on $n = 2, m = 1$ that `GreedyOffer` executes
  $\min(n, m) = 1 < 2 = \max(n, m)$ iterations (`main.tex` line 378).
- `observation1_counterexample`: refutes full-subscriber monotonicity (`Observation 1`,
  `main.tex` lines 394–404) when $K < n$ and unassigned subscribers receive
  $x_i = 0$ (`main.tex` line 286).
- `theorem1_counterexample_single_type`: refutes unconditional global optimality of `GreedyOffer`
  (`Theorem 1`, `main.tex` lines 408–410, and `Theorem 2`, `main.tex` lines 451–454) on a $k = 1$
  instance where ranking by total revenue $f_i(\delta_1)$ rather than marginal gain
  $\Delta_i(\delta_1)$ assigns the offer to a zero-churn subscriber and strictly reduces revenue.
- `theorem1_counterexample_heterogeneous`: refutes unconditional global optimality of `GreedyOffer`
  (`Theorem 1` and `Theorem 2`) on a $k = 2$ instance with zero baseline revenues ($\alpha_i = 1$,
  $f_i(x) = \Delta_i(x) \ge 0$), showing that heterogeneous offer denominations
  $\delta_1 \neq \delta_2$ cause greedy matching to be strictly suboptimal.
- `uniform_optimality_intended_witness`: non-degenerate $n = 2, k = 2$ instance with distinct
  interior churn rates $0 < \alpha_0 < \alpha_1 < 1$, positive rates $\gamma_i > 0$, positive
  top-ups $p_i > 0$, and positive uniform offer denomination $\delta_0 > 0$ jointly satisfying all
  hypotheses of `greedy_optimal_uniform_offers` and `OfferQueueInvariant`.
- `marginal_half_approx_intended_witness`: non-degenerate $n = 2, k = 2$ heterogeneous instance
  jointly satisfying all hypotheses of `marginalGreedy_half_approx`.

## Source correspondence

- `main.tex` line 378 (Section 3.3).
- `main.tex` lines 394–404 (`Observation 1`).
- `main.tex` lines 408–410 (`Theorem 1`) and lines 451–454
  (`Theorem 2`).
-/

public section

namespace Papers.arxiv_2308_12606

open scoped BigOperators

section Counterexamples

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h1

private lemma exp_neg_one_pos : 0 < Real.exp (-1 : ℝ) :=
  Real.exp_pos (-1 : ℝ)

private lemma exp_neg_one_lt_one : Real.exp (-1 : ℝ) < 1 := by
  linarith [exp_neg_one_lt_half]

/-- Counterexample to `main.tex` line 378 (Section 3.3): for $n = 2$ subscribers and
$m = K = 1$ available offer, `GreedyOffer` executes $\min(n, K) = 1 < 2 = \max(n, K)$ iterations. -/
theorem complexity_loop_count_counterexample :
    ∃ (α γ p : Fin 2 → ℝ) (δ : Fin 1 → ℝ) (cap : Fin 1 → ℕ),
      AdmissibleSubscribers α γ p ∧
      AdmissibleOffers δ ∧
      (greedyTrace α γ p δ cap).length = 1 ∧
      (greedyTrace α γ p δ cap).length < max (Fintype.card (Fin 2)) (totalOffers cap) := by
  refine ⟨![1, 0], ![1, 1], ![2, 1], ![1], ![1], ?_, ?_, ?_, ?_⟩
  · rw [admissibleSubscribers_iff]
    intro i
    fin_cases i <;> simp
  · rw [admissibleOffers_iff]
    intro j
    rcases Fin.exists_fin_one.mp ⟨j, rfl⟩ with rfl
    simp
  · rw [greedyTrace_length]
    simp [totalOffers_def]
  · rw [greedyTrace_length]
    simp [totalOffers_def]

/-- Counterexample to Observation 1 (`main.tex` lines 394–404):
with $n = 2$ subscribers ($\alpha_0 = 1, \gamma_0 = 1, p_0 = 2$ and
$\alpha_1 = 0, \gamma_1 = 1, p_1 = 1$) and $k = 1$ offer ($\delta_0 = 1, \mathrm{cap}_0 = 1$),
`GreedyOffer` selects subscriber $0$ first ($f_0(1) = 1 - e^{-1} > e^{-1} = f_1(1)$), leaving
subscriber $1$ unassigned with $x_1 = 0$, for which $f_1(0) = 1 > 1 - e^{-1} = f_0(1)$. -/
theorem observation1_counterexample :
    ∃ (α γ p : Fin 2 → ℝ) (δ : Fin 1 → ℝ) (cap : Fin 1 → ℕ),
      AdmissibleSubscribers α γ p ∧
      AdmissibleOffers δ ∧
      (∀ i, assignedOffer δ (greedyAssignment α γ p δ cap) i ≤ p i) ∧
      greedyTrace α γ p δ cap = [(0, 0)] ∧
      subscriberRevenue (α 0) (γ 0) (p 0) (assignedOffer δ (greedyAssignment α γ p δ cap) 0) <
        subscriberRevenue (α 1) (γ 1) (p 1) (assignedOffer δ (greedyAssignment α γ p δ cap) 1) := by
  let α : Fin 2 → ℝ := ![1, 0]
  let γ : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![2, 1]
  let δ : Fin 1 → ℝ := ![1]
  let cap : Fin 1 → ℕ := ![1]
  have hrev01 : subscriberRevenue (α 0) (γ 0) (p 0) (δ 0) = 1 - Real.exp (-1) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
    ring
  have hrev11 : subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) = Real.exp (-1) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
  have hstrict :
      subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) <
        subscriberRevenue (α 0) (γ 0) (p 0) (δ 0) := by
    rw [hrev01, hrev11]
    linarith [exp_neg_one_lt_half]
  have htr : greedyTrace α γ p δ cap = [(0, 0)] := by
    rw [greedyTrace_def]
    simp only [Fintype.card_fin]
    rw [greedyTraceAux_succ]
    have hne0 : (availPairs (Finset.univ : Finset (Fin 2)) cap).Nonempty :=
      ⟨(0, 0), (mem_availPairs (q := (0, 0))).mpr ⟨Finset.mem_univ _, by simp [cap]⟩⟩
    rw [dite_eq_left hne0]
    have hc0 : greedyChoice α γ p δ Finset.univ cap hne0 = (0, 0) := by
      have hmax := greedyChoice_max α γ p δ Finset.univ cap hne0
        ((mem_availPairs (q := (0, 0))).mpr ⟨Finset.mem_univ (0 : Fin 2), by simp [cap]⟩)
      rcases hch : greedyChoice α γ p δ Finset.univ cap hne0 with ⟨c1, c2⟩
      rw [hch] at hmax
      rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_one.mp ⟨c2, rfl⟩ with rfl
      · rfl
      · exfalso
        dsimp only at hmax
        linarith
    rw [hc0]
    dsimp only
    rw [greedyTraceAux_succ]
    have hne1 :
        ¬(availPairs ((Finset.univ : Finset (Fin 2)).erase 0)
          (Function.update cap 0 (cap 0 - 1))).Nonempty := by
      rw [availPairs_nonempty_iff]
      rintro ⟨_, j, hj⟩
      rcases Fin.exists_fin_one.mp ⟨j, rfl⟩ with rfl
      simp [cap] at hj
    rw [dite_eq_right hne1]
  refine ⟨α, γ, p, δ, cap, ?_, ?_, ?_, htr, ?_⟩
  · rw [admissibleSubscribers_iff]
    intro i
    fin_cases i <;> simp [α, γ, p]
  · rw [admissibleOffers_iff]
    intro j
    rcases Fin.exists_fin_one.mp ⟨j, rfl⟩ with rfl
    simp [δ]
  · intro i
    fin_cases i <;>
      simp [assignedOffer_def, greedyAssignment_def, htr, traceToMatrix_apply, δ, p]
  · have ha0 : assignedOffer δ (greedyAssignment α γ p δ cap) 0 = 1 := by
      simp [assignedOffer_def, greedyAssignment_def, htr, traceToMatrix_apply, δ]
    have ha1 : assignedOffer δ (greedyAssignment α γ p δ cap) 1 = 0 := by
      simp [assignedOffer_def, greedyAssignment_def, htr, traceToMatrix_apply, δ]
    rw [ha0, ha1, subscriberRevenue_zero]
    have h0_eq : subscriberRevenue (α 0) (γ 0) (p 0) 1 = 1 - Real.exp (-1) := by
      simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p]
      ring
    have h1_eq : (1 - α 1) * p 1 = 1 := by simp [α, p]
    rw [h0_eq, h1_eq]
    linarith [exp_neg_one_pos]

/-- First counterexample to Theorem 1 (`main.tex` lines 408–410) and Theorem 2 (`main.tex`
lines 451–454): even with $k = 1$ offer type ($\delta_0 = 1, \mathrm{cap}_0 = 1$) and $n = 2$
subscribers ($\alpha_0 = 0, \gamma_0 = 1, p_0 = 10$ and $\alpha_1 = 1, \gamma_1 = 1, p_1 = 5$),
`GreedyOffer` assigns the offer to subscriber $0$ (whose revenue drops from $10$ to $9 + e^{-1}$),
achieving total revenue $9 + e^{-1}$, whereas assigning the offer to subscriber $1$ is feasible
and achieves strictly larger total revenue $14 - 4 e^{-1}$. -/
theorem theorem1_counterexample_single_type :
    ∃ (α γ p : Fin 2 → ℝ) (δ : Fin 1 → ℝ) (cap : Fin 1 → ℕ) (Y : Matrix (Fin 2) (Fin 1) ℕ),
      AdmissibleSubscribers α γ p ∧
      AdmissibleOffers δ ∧
      IsFeasibleAssignment cap Y ∧
      totalExpectedRevenue α γ p δ (greedyAssignment α γ p δ cap) <
        totalExpectedRevenue α γ p δ Y := by
  let α : Fin 2 → ℝ := ![0, 1]
  let γ : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![10, 5]
  let δ : Fin 1 → ℝ := ![1]
  let cap : Fin 1 → ℕ := ![1]
  let Y : Matrix (Fin 2) (Fin 1) ℕ := Matrix.of fun i _ => if i = 1 then 1 else 0
  have hrev01 : subscriberRevenue (α 0) (γ 0) (p 0) (δ 0) = 9 + Real.exp (-1) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
    ring
  have hrev11 : subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) = 4 - 4 * Real.exp (-1) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
    ring
  have hstrict :
      subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) <
        subscriberRevenue (α 0) (γ 0) (p 0) (δ 0) := by
    rw [hrev01, hrev11]
    linarith [exp_neg_one_pos]
  have htr : greedyTrace α γ p δ cap = [(0, 0)] := by
    rw [greedyTrace_def]
    simp only [Fintype.card_fin]
    rw [greedyTraceAux_succ]
    have hne0 : (availPairs (Finset.univ : Finset (Fin 2)) cap).Nonempty :=
      ⟨(0, 0), (mem_availPairs (q := (0, 0))).mpr ⟨Finset.mem_univ _, by simp [cap]⟩⟩
    rw [dite_eq_left hne0]
    have hc0 : greedyChoice α γ p δ Finset.univ cap hne0 = (0, 0) := by
      have hmax := greedyChoice_max α γ p δ Finset.univ cap hne0
        ((mem_availPairs (q := (0, 0))).mpr ⟨Finset.mem_univ (0 : Fin 2), by simp [cap]⟩)
      rcases hch : greedyChoice α γ p δ Finset.univ cap hne0 with ⟨c1, c2⟩
      rw [hch] at hmax
      rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_one.mp ⟨c2, rfl⟩ with rfl
      · rfl
      · exfalso
        dsimp only at hmax
        linarith
    rw [hc0]
    dsimp only
    rw [greedyTraceAux_succ]
    have hne1 :
        ¬(availPairs ((Finset.univ : Finset (Fin 2)).erase 0)
          (Function.update cap 0 (cap 0 - 1))).Nonempty := by
      rw [availPairs_nonempty_iff]
      rintro ⟨_, j, hj⟩
      rcases Fin.exists_fin_one.mp ⟨j, rfl⟩ with rfl
      simp [cap] at hj
    rw [dite_eq_right hne1]
  refine ⟨α, γ, p, δ, cap, Y, ?_, ?_, ?_, ?_⟩
  · rw [admissibleSubscribers_iff]
    intro i
    fin_cases i <;> simp [α, γ, p]
  · rw [admissibleOffers_iff]
    intro j
    rcases Fin.exists_fin_one.mp ⟨j, rfl⟩ with rfl
    simp [δ]
  · rw [isFeasibleAssignment_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Y]
    · intro j
      rcases Fin.exists_fin_one.mp ⟨j, rfl⟩ with rfl
      simp [Y, cap]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Y]
  · have hG_val :
        totalExpectedRevenue α γ p δ (greedyAssignment α γ p δ cap) = 9 + Real.exp (-1) := by
      simp [totalExpectedRevenue_def, assignedOffer_def, greedyAssignment_def, htr,
        traceToMatrix_apply, subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ,
        Finset.filter_eq']
      ring
    have hY_val : totalExpectedRevenue α γ p δ Y = 14 - 4 * Real.exp (-1) := by
      simp [totalExpectedRevenue_def, assignedOffer_def, Y, subscriberRevenue_def,
        acceptanceProb_def, α, γ, p, δ]
      ring
    rw [hG_val, hY_val]
    linarith [exp_neg_one_lt_one]

/-- Second counterexample to Theorem 1 and Theorem 2 (`main.tex` lines 408–454):
even when all subscribers have zero no-offer baseline revenue ($\alpha_i = 1$, so
$f_i(x) = \Delta_i(x) \ge 0$), heterogeneous offer denominations $\delta = [1, 2]$ with
$\mathrm{cap} = [1, 1]$ and subscribers $(p_0 = 2, \gamma_0 = 1)$ and $(p_1 = 5/2, \gamma_1 = 1)$
cause `GreedyOffer` to pick $(1, 0)$ then $(0, 1)$ for revenue $\frac{3}{2}(1 - e^{-1})$, whereas
matching $(0, 0)$ and $(1, 1)$ achieves strictly larger revenue
$(1 - e^{-1}) + \frac{1}{2}(1 - e^{-2})$. -/
theorem theorem1_counterexample_heterogeneous :
    ∃ (α γ p : Fin 2 → ℝ) (δ : Fin 2 → ℝ) (cap : Fin 2 → ℕ) (Y : Matrix (Fin 2) (Fin 2) ℕ),
      AdmissibleSubscribers α γ p ∧
      AdmissibleOffers δ ∧
      (∀ i j, 0 ≤ marginalRevenue (α i) (γ i) (p i) (δ j)) ∧
      IsFeasibleAssignment cap Y ∧
      totalExpectedRevenue α γ p δ (greedyAssignment α γ p δ cap) <
        totalExpectedRevenue α γ p δ Y := by
  let α : Fin 2 → ℝ := ![1, 1]
  let γ : Fin 2 → ℝ := ![1, 1]
  let p : Fin 2 → ℝ := ![2, 5 / 2]
  let δ : Fin 2 → ℝ := ![1, 2]
  let cap : Fin 2 → ℕ := ![1, 1]
  let Y : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j => if i = j then 1 else 0
  have hf00 : subscriberRevenue (α 0) (γ 0) (p 0) (δ 0) = 1 - Real.exp (-1) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
    ring
  have hf01 : subscriberRevenue (α 0) (γ 0) (p 0) (δ 1) = 0 := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
  have hf10 : subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) = (3 / 2) * (1 - Real.exp (-1)) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
    ring
  have hf11 : subscriberRevenue (α 1) (γ 1) (p 1) (δ 1) = (1 / 2) * (1 - Real.exp (-2)) := by
    simp [subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
    ring
  have hexp2 : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) := by
    rw [← Real.exp_add]
    norm_num
  have h11_lt_10 :
      subscriberRevenue (α 1) (γ 1) (p 1) (δ 1) <
        subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) := by
    rw [hf10, hf11, hexp2]
    have hpos : 0 < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt_one]
    have hsq : Real.exp (-1) * Real.exp (-1) < 1 * 1 := by
      nlinarith [exp_neg_one_pos, exp_neg_one_lt_one]
    nlinarith [exp_neg_one_pos]
  have h00_lt_10 :
      subscriberRevenue (α 0) (γ 0) (p 0) (δ 0) <
        subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) := by
    rw [hf00, hf10]
    linarith [exp_neg_one_lt_one]
  have h01_lt_10 :
      subscriberRevenue (α 0) (γ 0) (p 0) (δ 1) <
        subscriberRevenue (α 1) (γ 1) (p 1) (δ 0) := by
    rw [hf01, hf10]
    linarith [exp_neg_one_lt_one]
  have htr : greedyTrace α γ p δ cap = [(1, 0), (0, 1)] := by
    rw [greedyTrace_def]
    simp only [Fintype.card_fin]
    rw [greedyTraceAux_succ]
    have hne0 : (availPairs (Finset.univ : Finset (Fin 2)) cap).Nonempty :=
      ⟨(1, 0), (mem_availPairs (q := (1, 0))).mpr ⟨Finset.mem_univ _, by simp [cap]⟩⟩
    rw [dite_eq_left hne0]
    have hc0 : greedyChoice α γ p δ Finset.univ cap hne0 = (1, 0) := by
      have hmax := greedyChoice_max α γ p δ Finset.univ cap hne0
        ((mem_availPairs (q := (1, 0))).mpr ⟨Finset.mem_univ (1 : Fin 2), by simp [cap]⟩)
      rcases hch : greedyChoice α γ p δ Finset.univ cap hne0 with ⟨c1, c2⟩
      rw [hch] at hmax
      rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨c2, rfl⟩ with rfl | rfl
      · exfalso; dsimp only at hmax; linarith
      · exfalso; dsimp only at hmax; linarith
      · rfl
      · exfalso; dsimp only at hmax; linarith
    rw [hc0]
    dsimp only
    rw [greedyTraceAux_succ]
    let S1 : Finset (Fin 2) := (Finset.univ : Finset (Fin 2)).erase 1
    let rem1 : Fin 2 → ℕ := Function.update cap 0 (cap 0 - 1)
    have hne1 : (availPairs S1 rem1).Nonempty :=
      ⟨(0, 1), (mem_availPairs (q := (0, 1))).mpr ⟨by simp [S1], by simp [rem1, cap]⟩⟩
    rw [dite_eq_left hne1]
    have hc1 : greedyChoice α γ p δ S1 rem1 hne1 = (0, 1) := by
      have hmem := mem_availPairs.mp (greedyChoice_mem α γ p δ S1 rem1 hne1)
      rcases hch : greedyChoice α γ p δ S1 rem1 hne1 with ⟨c1, c2⟩
      rw [hch] at hmem
      obtain ⟨hmem1, hmem2⟩ := hmem
      rcases Fin.exists_fin_two.mp ⟨c1, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨c2, rfl⟩ with rfl | rfl
      · exfalso; simp [rem1, cap] at hmem2
      · rfl
      · exfalso; simp [S1] at hmem1
      · exfalso; simp [S1] at hmem1
    rw [hc1]
    dsimp only
    rw [greedyTraceAux_zero]
  refine ⟨α, γ, p, δ, cap, Y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [admissibleSubscribers_iff]
    intro i
    fin_cases i <;> norm_num [α, γ, p]
  · rw [admissibleOffers_iff]
    intro j
    fin_cases j <;> simp [δ]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [marginalRevenue_def, acceptanceProb_def, α, γ, p, δ]
    all_goals
      nlinarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0),
        Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)]
  · rw [isFeasibleAssignment_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Y]
    · intro j
      fin_cases j <;> simp [Y, cap]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Y]
  · have hG_val :
        totalExpectedRevenue α γ p δ (greedyAssignment α γ p δ cap) =
          (3 / 2) * (1 - Real.exp (-1)) := by
      simp [totalExpectedRevenue_def, assignedOffer_def, greedyAssignment_def, htr,
        traceToMatrix_apply, subscriberRevenue_def, acceptanceProb_def, α, γ, p, δ]
      ring
    have hY_val :
        totalExpectedRevenue α γ p δ Y =
          (1 - Real.exp (-1)) + (1 / 2) * (1 - Real.exp (-2)) := by
      simp [totalExpectedRevenue_def, assignedOffer_def, Y, subscriberRevenue_def,
        acceptanceProb_def, α, γ, p, δ]
      ring
    rw [hG_val, hY_val, hexp2]
    have hpos : 0 < 1 - Real.exp (-1) := by linarith [exp_neg_one_lt_one]
    have hfactor :
        (1 - Real.exp (-1)) + (1 / 2) * (1 - Real.exp (-1) * Real.exp (-1)) -
          (3 / 2) * (1 - Real.exp (-1)) =
        (1 / 2) * (1 - Real.exp (-1)) * Real.exp (-1) := by ring
    nlinarith [exp_neg_one_pos]

end Counterexamples

section IntendedDomainWitnesses

/-- Non-degenerate intended-domain witness for `greedy_optimal_uniform_offers` and
`initOfferQueueSystem_invariant` on $n = 2$ interior subscribers ($\alpha_0 = 1/2, p_0 = 10$ and
$\alpha_1 = 3/4, p_1 = 20$, so $(1 - \alpha_i)p_i = 5$ for both subscribers) and $k = 2$ offer
types with uniform denomination $\delta_0 = 2$ and capacities $\mathrm{cap} = [1, 1]$. -/
theorem uniform_optimality_intended_witness :
    ∃ (α γ p : Fin 2 → ℝ) (δ : Fin 2 → ℝ) (cap : Fin 2 → ℕ),
      AdmissibleSubscribers α γ p ∧
      AdmissibleOffers δ ∧
      (∀ i, 0 < α i ∧ α i < 1 ∧ 0 < γ i ∧ 0 < p i) ∧
      (∀ j, 0 < cap j) ∧
      OfferQueueInvariant α γ p δ (initOfferQueueSystem α γ p δ cap) ∧
      IsOptimalAssignment α γ p δ cap (greedyAssignment α γ p δ cap) := by
  let α : Fin 2 → ℝ := ![1 / 2, 3 / 4]
  let γ : Fin 2 → ℝ := ![1, 2]
  let p : Fin 2 → ℝ := ![10, 20]
  let δ : Fin 2 → ℝ := ![2, 2]
  let cap : Fin 2 → ℕ := ![1, 1]
  refine ⟨α, γ, p, δ, cap, ?_, ?_, ?_, ?_, initOfferQueueSystem_invariant α γ p δ cap, ?_⟩
  · rw [admissibleSubscribers_iff]
    intro i
    fin_cases i <;> norm_num [α, γ, p]
  · rw [admissibleOffers_iff]
    intro j
    fin_cases j <;> norm_num [δ]
  · intro i
    fin_cases i <;> norm_num [α, γ, p]
  · intro j
    fin_cases j <;> simp [cap]
  · refine greedy_optimal_uniform_offers α γ p δ cap 2 5 ?_ ?_ ?_
    · intro j
      fin_cases j <;> rfl
    · intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change (1 - (1 / 2 : ℝ)) * 10 = 5; norm_num
      · change (1 - (3 / 4 : ℝ)) * 20 = 5; norm_num
    · intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [marginalRevenue_def, acceptanceProb_def]
        refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) ?_
        · change -((1 : ℝ)) * 2 ≤ 0; norm_num
        · change 0 ≤ (1 / 2 : ℝ) * 10 - 2; norm_num
      · rw [marginalRevenue_def, acceptanceProb_def]
        refine mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_)) ?_
        · change -((2 : ℝ)) * 2 ≤ 0; norm_num
        · change 0 ≤ (3 / 4 : ℝ) * 20 - 2; norm_num

/-- Non-degenerate intended-domain witness for `marginalGreedy_half_approx` on $n = 2$ interior
subscribers and $k = 2$ heterogeneous offer types ($\delta = [1, 3]$). -/
theorem marginal_half_approx_intended_witness :
    ∃ (α γ p : Fin 2 → ℝ) (δ : Fin 2 → ℝ) (cap : Fin 2 → ℕ),
      AdmissibleSubscribers α γ p ∧
      AdmissibleOffers δ ∧
      (∀ i, 0 < α i ∧ α i < 1 ∧ 0 < γ i ∧ 0 < p i) ∧
      IsFeasibleAssignment cap (marginalGreedyAssignment α γ p δ cap) ∧
      ∀ Y, IsFeasibleAssignment cap Y →
        totalExpectedRevenue α γ p δ Y - totalExpectedRevenue α γ p δ 0 ≤
          2 * (totalExpectedRevenue α γ p δ (marginalGreedyAssignment α γ p δ cap) -
            totalExpectedRevenue α γ p δ 0) := by
  let α : Fin 2 → ℝ := ![1 / 2, 3 / 4]
  let γ : Fin 2 → ℝ := ![1, 2]
  let p : Fin 2 → ℝ := ![8, 12]
  let δ : Fin 2 → ℝ := ![1, 3]
  let cap : Fin 2 → ℕ := ![1, 1]
  refine ⟨α, γ, p, δ, cap, ?_, ?_, ?_, marginalGreedyAssignment_isFeasible α γ p δ cap, ?_⟩
  · rw [admissibleSubscribers_iff]
    intro i
    fin_cases i <;> norm_num [α, γ, p]
  · rw [admissibleOffers_iff]
    intro j
    fin_cases j <;> norm_num [δ]
  · intro i
    fin_cases i <;> norm_num [α, γ, p]
  · intro Y hY
    exact marginalGreedy_half_approx α γ p δ cap hY

end IntendedDomainWitnesses

end Papers.arxiv_2308_12606
