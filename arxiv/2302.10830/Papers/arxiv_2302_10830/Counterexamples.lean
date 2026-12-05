module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negash Medhin, Andrew Papanicolaou, Marwen
   Zrida, "Partial-Information Q-Learning for General Two-Player Stochastic Games",
   arXiv:2302.10830 (v1), https://arxiv.org/abs/2302.10830. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_10830.StochasticBounds

import Mathlib.Analysis.PSeries

/-!
# Formal Refutations of Section 3.3 Convergence Claims (`arXiv:2302.10830v1`)

This module commits standard-Lean-axioms-only refutations of the three Section 3.3 convergence
claims in Negash Medhin, Andrew Papanicolaou, and Marwen Zrida,
*"Partial-Information Q-Learning for General Two-Player Stochastic Games"*, `arXiv:2302.10830v1`
under all standing probabilistic and stochastic-approximation hypotheses
(`IsPartialInfoGameProcess`, bounded rewards, and Robbins–Monro step sizes):

1. **Refutation of Lemma 3.1, Part 1 (`\label{lemma:partial_info_convergence1}`,
   `main.tex` lines 371–397)**:
   `refutes_lemma_partial_info_convergence1` constructs an explicit `IsPartialInfoGameProcess` on
   $S = \mathrm{Unit}$, $A^1 = \mathrm{Unit}$, $A^2 = \mathrm{Bool}$, $\gamma_1 = \gamma_2 = 1/2$,
   $c_t = 1/(t+2)$, and bounded rewards $|r^i| \le 1$ (with `sgStepSize` diverging for every
   $(s, a^1)$ and every $(s, a^2)$) such that $\|\overline{Q}_t^1\| \le 1$ and
   $\sum_{t=0}^\infty \|\overline{Q}_{t+1}^1 - \overline{Q}_t^1\|^2 < \infty$, yet
   $\overline{Q}_t^1$ oscillates strictly inside $(1/8, 7/8)$ for $t \ge 1$ and does not converge.
2. **Refutation of Lemma 3.2 (`\label{lemma:partial_info_convergence2}`,
   `main.tex` lines 415–442)**:
   `refutes_lemma_partial_info_convergence2` constructs an explicit `IsPartialInfoGameProcess`
   where Player 2 alternates optimal pure actions at even and odd steps, proving that both
   $\|\overline{Q}_t^1 - \widetilde{Q}_t^1\| \not\to 0$ and the literal
   $\max_{\pi \in \mathcal{P}(A^1)}$ auxiliary sequence `\eqref{eq:fixed_point_t}`
   (`sgMaxAuxFixedPointSeq`) satisfies $\|\overline{Q}_t^1 - \widetilde{Q}_t^{\max}\| \not\to 0$
   (`not_tendsto_norm_sub_sgAuxFixedPointSeq_of_alternating_opponent`).
3. **Refutation of Theorem 3.1 (`\label{thm:partial_info_convergence}`,
   `main.tex` lines 444–473)**:
   `refutes_thm_partial_info_convergence` proves on the oscillating `IsPartialInfoGameProcess`
   that neither does the full sequence $\overline{Q}_t^1$ converge, nor does there exist any
   strictly increasing subsequence $\varphi$ along which $(\overline{Q}_{\varphi(\ell)}^1,
   \overline{Q}_{\varphi(\ell)}^2, \overline{\pi}_{\varphi(\ell)}^1,
   \overline{\pi}_{\varphi(\ell)}^2)$ converges to any partial-information marginal $Q$-fixed point
   (`IsMarginalQFixedPoint`).

## Main declarations

* `Papers.arxiv_2302_10830.sgOscillatingStep`,
  `Papers.arxiv_2302_10830.sgOscillatingStateSeq`,
  `Papers.arxiv_2302_10830.exists_oscillating_sgPartialInfoQSeq_under_standing_assumptions`.
* `Papers.arxiv_2302_10830.not_tendsto_norm_sub_sgAuxFixedPointSeq_of_alternating_opponent`,
  `Papers.arxiv_2302_10830.sgMaxAuxFixedPointSeq_eq_sgAuxFixedPointSeq_unit`.
* `Papers.arxiv_2302_10830.refutes_lemma_partial_info_convergence1`,
  `Papers.arxiv_2302_10830.refutes_lemma_partial_info_convergence2`,
  `Papers.arxiv_2302_10830.refutes_thm_partial_info_convergence`.

## Source correspondence

* `main.tex` (`arXiv:2302.10830v1`):
  * `\label{lemma:partial_info_convergence1}` (Lemma 3.1, lines 371–397):
    `Papers.arxiv_2302_10830.refutes_lemma_partial_info_convergence1`,
    `Papers.arxiv_2302_10830.exists_oscillating_sgPartialInfoQSeq_under_standing_assumptions`.
  * `\eqref{eq:fixed_point_t}`, `\label{lemma:partial_info_convergence2}` (Lemma 3.2,
    lines 403–442):
    `Papers.arxiv_2302_10830.sgMaxAuxFixedPointSeq_eq_sgAuxFixedPointSeq_unit`,
    `Papers.arxiv_2302_10830.not_tendsto_norm_sub_sgAuxFixedPointSeq_of_alternating_opponent`,
    `Papers.arxiv_2302_10830.refutes_lemma_partial_info_convergence2`.
  * `\label{thm:partial_info_convergence}` (Theorem 3.1, lines 444–473):
    `Papers.arxiv_2302_10830.refutes_thm_partial_info_convergence`.

## Formalization Notes

See `Papers/arxiv_2302_10830/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full documentation of the three Section 3.3 formal refutations.
-/

public section

namespace Papers.arxiv_2302_10830

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology

/-! ### 1. Oscillating epoch-switching trajectory (`lemma:partial_info_convergence1`) -/

/-- Feedback state `(q_t, dir_t)` for constructing an oscillating partial-information $Q$-learning
trajectory under any Robbins–Monro step-size sequence $c_t$: when `dir_t = true`, Player 2 plays
`true` ($r_1 = 1/2$), driving $q_t$ upward toward $1$ until $q_{t+1} \ge 3/4$; when
`dir_t = false`, Player 2 plays `false` ($r_1 = 0$), driving $q_t$ downward toward $0$ until
$q_{t+1} \le 1/4$. -/
noncomputable def sgOscillatingStep (c : ℕ → ℝ) (t : ℕ) (st : ℝ × Bool) : ℝ × Bool :=
  let q_next :=
    (1 - c t) * st.1 + c t * ((if st.2 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * st.1)
  let dir_next := if st.2 then decide (q_next < 3 / 4) else decide (q_next ≤ 1 / 4)
  (q_next, dir_next)

lemma sgOscillatingStep_apply (c : ℕ → ℝ) (t : ℕ) (st : ℝ × Bool) :
    sgOscillatingStep c t st =
      (let q_next :=
        (1 - c t) * st.1 + c t * ((if st.2 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * st.1)
      let dir_next := if st.2 then decide (q_next < 3 / 4) else decide (q_next ≤ 1 / 4)
      (q_next, dir_next)) := by
  rw [sgOscillatingStep]

/-- Trajectory `(q_t, dir_t)` generated by `sgOscillatingStep` from `(0, true)`. -/
noncomputable def sgOscillatingStateSeq (c : ℕ → ℝ) : ℕ → ℝ × Bool
  | 0 => (0, true)
  | t + 1 => sgOscillatingStep c t (sgOscillatingStateSeq c t)

@[simp]
lemma sgOscillatingStateSeq_zero (c : ℕ → ℝ) :
    sgOscillatingStateSeq c 0 = (0, true) := by
  rw [sgOscillatingStateSeq]

@[simp]
lemma sgOscillatingStateSeq_succ (c : ℕ → ℝ) (t : ℕ) :
    sgOscillatingStateSeq c (t + 1) = sgOscillatingStep c t (sgOscillatingStateSeq c t) := by
  rw [sgOscillatingStateSeq]

private lemma sgOscillatingStateSeq_mem_Icc
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1) (t : ℕ) :
    0 ≤ (sgOscillatingStateSeq c t).1 ∧ (sgOscillatingStateSeq c t).1 ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
    dsimp only
    cases hdir : (sgOscillatingStateSeq c t).2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor <;> nlinarith [hc₀ t, hc₁ t]
    · constructor <;> nlinarith [hc₀ t, hc₁ t]

private lemma sgOscillatingStateSeq_dir_invariant (c : ℕ → ℝ) (t : ℕ) :
    ((sgOscillatingStateSeq c t).2 = true → (sgOscillatingStateSeq c t).1 < 3 / 4) ∧
    ((sgOscillatingStateSeq c t).2 = false → 1 / 4 < (sgOscillatingStateSeq c t).1) := by
  cases t with
  | zero => simp
  | succ t =>
    rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
    dsimp only
    cases hdir : (sgOscillatingStateSeq c t).2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro h; rw [decide_eq_true_eq] at h; linarith
      · intro h; rw [decide_eq_false_iff_not, not_le] at h; exact h
    · constructor
      · intro h; rw [decide_eq_true_eq] at h; exact h
      · intro h; rw [decide_eq_false_iff_not, not_lt] at h; linarith

private lemma sgOscillatingStateSeq_not_ev_true_or_false
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1) (hc_div : ¬ Summable c) :
    (¬ ∀ᶠ t in atTop, (sgOscillatingStateSeq c t).2 = true) ∧
    (¬ ∀ᶠ t in atTop, (sgOscillatingStateSeq c t).2 = false) := by
  let st := sgOscillatingStateSeq c
  have hbd : ∀ t, |((st t).1)| ≤ 1 := fun t ↦
    abs_le.mpr ⟨by linarith [(sgOscillatingStateSeq_mem_Icc hc₀ hc₁ t).1],
      (sgOscillatingStateSeq_mem_Icc hc₀ hc₁ t).2⟩
  have h_not_ev_true : ¬ ∀ᶠ t in atTop, (st t).2 = true := by
    rw [eventually_atTop]
    rintro ⟨T, hT⟩
    have hq_lt : ∀ t ≥ T, (st (t + 1)).1 < 3 / 4 := fun t ht ↦ by
      have hdir_t : (sgOscillatingStateSeq c t).2 = true := hT t ht
      have hdir_succ : (st (t + 1)).2 = true := hT (t + 1) (by omega)
      dsimp only [st] at hdir_succ ⊢
      rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hdir_succ ⊢
      dsimp only at hdir_succ ⊢
      simp only [hdir_t, ↓reduceIte, decide_eq_true_eq] at hdir_succ ⊢
      exact hdir_succ
    have hq_le : ∀ t ≥ T, (st t).1 ≤ 3 / 4 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · by_cases hT1 : (st T).1 ≤ 3 / 4
        · exact hT1
        · push Not at hT1
          have hstepT : (st (T + 1)).1 = (1 - c T / 2) * (st T).1 + c T / 2 := by
            have hdirT := hT T le_rfl
            dsimp only [st] at hdirT ⊢
            rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
            simp only [hdirT, ↓reduceIte]; ring
          nlinarith [hq_lt T le_rfl, hc₀ T, hc₁ T]
      · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        exact (hq_lt k (by omega)).le
    have hinc : ∀ t ≥ T, c t / 8 ≤ (st (t + 1)).1 - (st t).1 := fun t ht ↦ by
      have hdir_t := hT t ht
      have hstep : (st (t + 1)).1 - (st t).1 = c t / 2 * (1 - (st t).1) := by
        dsimp only [st] at hdir_t ⊢
        rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
        simp only [hdir_t, ↓reduceIte]; ring
      rw [hstep]; nlinarith [hq_le t ht, hc₀ t]
    have hsum_le : ∀ n : ℕ, ∑ k ∈ range n, c (k + T) ≤ 16 := fun n ↦ by
      have htele : ∑ k ∈ range n, ((st (k + 1 + T)).1 - (st (k + T)).1) =
          (st (n + T)).1 - (st T).1 := by
        simpa only [Nat.zero_add] using sum_range_sub (fun k ↦ (st (k + T)).1) n
      have h1 : ∑ k ∈ range n, (c (k + T) / 8) ≤ (st (n + T)).1 - (st T).1 := by
        rw [← htele]
        refine sum_le_sum fun k _ ↦ ?_
        simpa only [Nat.add_right_comm k 1 T] using hinc (k + T) (by omega)
      rw [← sum_div] at h1
      linarith [(abs_le.mp (hbd (n + T))).1, (abs_le.mp (hbd (n + T))).2,
        (abs_le.mp (hbd T)).1, (abs_le.mp (hbd T)).2]
    exact hc_div ((summable_nat_add_iff T).mp
      (summable_of_sum_range_le (fun k ↦ hc₀ (k + T)) hsum_le))
  have h_not_ev_false : ¬ ∀ᶠ t in atTop, (st t).2 = false := by
    rw [eventually_atTop]
    rintro ⟨T, hT⟩
    have hq_gt : ∀ t ≥ T, 1 / 4 < (st (t + 1)).1 := fun t ht ↦ by
      have hdir_t : (sgOscillatingStateSeq c t).2 = false := hT t ht
      have hdir_succ : (st (t + 1)).2 = false := hT (t + 1) (by omega)
      dsimp only [st] at hdir_succ ⊢
      rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hdir_succ ⊢
      dsimp only at hdir_succ ⊢
      simp only [hdir_t, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
        not_le] at hdir_succ ⊢
      exact hdir_succ
    have hq_ge : ∀ t ≥ T, 1 / 4 ≤ (st t).1 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hlt
      · by_cases hT1 : 1 / 4 ≤ (st T).1
        · exact hT1
        · push Not at hT1
          have hstepT : (st (T + 1)).1 = (1 - c T / 2) * (st T).1 := by
            have hdirT := hT T le_rfl
            dsimp only [st] at hdirT ⊢
            rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
            simp only [hdirT, Bool.false_eq_true, ↓reduceIte]; ring
          nlinarith [hq_gt T le_rfl, hc₀ T, hc₁ T]
      · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        exact (hq_gt k (by omega)).le
    have hdec : ∀ t ≥ T, c t / 8 ≤ (st t).1 - (st (t + 1)).1 := fun t ht ↦ by
      have hdir_t := hT t ht
      have hstep : (st t).1 - (st (t + 1)).1 = c t / 2 * (st t).1 := by
        dsimp only [st] at hdir_t ⊢
        rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
        simp only [hdir_t, Bool.false_eq_true, ↓reduceIte]; ring
      rw [hstep]; nlinarith [hq_ge t ht, hc₀ t]
    have hsum_le : ∀ n : ℕ, ∑ k ∈ range n, c (k + T) ≤ 16 := fun n ↦ by
      have htele : ∑ k ∈ range n, ((st (k + 1 + T)).1 - (st (k + T)).1) =
          (st (n + T)).1 - (st T).1 := by
        simpa only [Nat.zero_add] using sum_range_sub (fun k ↦ (st (k + T)).1) n
      have hneg : ∑ k ∈ range n, ((st (k + T)).1 - (st (k + 1 + T)).1) =
          -∑ k ∈ range n, ((st (k + 1 + T)).1 - (st (k + T)).1) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      have h1 : ∑ k ∈ range n, (c (k + T) / 8) ≤ (st T).1 - (st (n + T)).1 := by
        have hle : ∑ k ∈ range n, (c (k + T) / 8) ≤
            ∑ k ∈ range n, ((st (k + T)).1 - (st (k + 1 + T)).1) :=
          sum_le_sum fun k _ ↦ by
            simpa only [Nat.add_right_comm k 1 T] using hdec (k + T) (by omega)
        linarith
      rw [← sum_div] at h1
      linarith [(abs_le.mp (hbd (n + T))).1, (abs_le.mp (hbd (n + T))).2,
        (abs_le.mp (hbd T)).1, (abs_le.mp (hbd T)).2]
    exact hc_div ((summable_nat_add_iff T).mp
      (summable_of_sum_range_le (fun k ↦ hc₀ (k + T)) hsum_le))
  exact ⟨h_not_ev_true, h_not_ev_false⟩

private lemma sgOscillatingStateSeq_not_summable_true_false
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1) (hc_div : ¬ Summable c) :
    (¬ Summable (fun t ↦ if (sgOscillatingStateSeq c t).2 = true then c t else 0)) ∧
    (¬ Summable (fun t ↦ if (sgOscillatingStateSeq c t).2 = false then c t else 0)) := by
  let st := sgOscillatingStateSeq c
  obtain ⟨h_not_ev_true, h_not_ev_false⟩ :=
    sgOscillatingStateSeq_not_ev_true_or_false hc₀ hc₁ hc_div
  have hfreq_false : ∀ T, ∃ t ≥ T, (st t).2 = false := by
    intro T; by_contra! h; exact h_not_ev_true (eventually_atTop.mpr ⟨T, fun t ht ↦
      Bool.eq_true_of_not_eq_false (h t ht)⟩)
  have hfreq_true : ∀ T, ∃ t ≥ T, (st t).2 = true := by
    intro T; by_contra! h; exact h_not_ev_false (eventually_atTop.mpr ⟨T, fun t ht ↦
      Bool.eq_false_of_not_eq_true (h t ht)⟩)
  classical
  constructor
  · intro hsum
    have hcauchy : CauchySeq (fun n ↦ ∑ t ∈ range n, if (st t).2 = true then c t else 0) :=
      hsum.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨T, hT⟩ := Metric.cauchySeq_iff.mp hcauchy (1 / 2) (by norm_num)
    obtain ⟨t₀, _, ht₀⟩ := hfreq_false T
    have hex₁ : ∃ k, t₀ ≤ k ∧ (st k).2 = true := by
      obtain ⟨k, hk1, hk2⟩ := hfreq_true t₀; exact ⟨k, hk1, hk2⟩
    let t₁ := Nat.find hex₁
    have ht₁_spec : t₀ ≤ t₁ ∧ (st t₁).2 = true := Nat.find_spec hex₁
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_spec.1 fun h ↦ by
      have h' := ht₁_spec.2
      rw [← h, ht₀] at h'
      exact Bool.false_ne_true h'
    have ht₁_prev : (st (t₁ - 1)).2 = false := by
      have hmin := Nat.find_min hex₁ (show t₁ - 1 < t₁ by omega)
      push Not at hmin
      exact Bool.eq_false_of_not_eq_true (hmin (by omega))
    have hq_t₁ : (st t₁).1 ≤ 1 / 4 := by
      have ht₁_eq : t₁ = (t₁ - 1) + 1 := by omega
      have hdir : (sgOscillatingStateSeq c t₁).2 = true := ht₁_spec.2
      dsimp only [st] at ht₁_prev ⊢
      rw [ht₁_eq, sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hdir ⊢
      dsimp only at hdir ⊢
      simp only [ht₁_prev, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdir ⊢
      exact hdir
    have hex₂ : ∃ k, t₁ ≤ k ∧ (st k).2 = false := by
      obtain ⟨k, hk1, hk2⟩ := hfreq_false t₁; exact ⟨k, hk1, hk2⟩
    let t₂ := Nat.find hex₂
    have ht₂_spec : t₁ ≤ t₂ ∧ (st t₂).2 = false := Nat.find_spec hex₂
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂_spec.1 fun h ↦ by
      have h' := ht₂_spec.2
      rw [← h, ht₁_spec.2] at h'
      exact Bool.false_ne_true h'.symm
    have h_all_true : ∀ u, t₁ ≤ u → u < t₂ → (st u).2 = true := fun u hu1 hu2 ↦ by
      have hmin := Nat.find_min hex₂ hu2
      push Not at hmin
      exact Bool.eq_true_of_not_eq_false (hmin hu1)
    have ht₂_prev : (st (t₂ - 1)).2 = true := h_all_true (t₂ - 1) (by omega) (by omega)
    have hq_t₂ : 3 / 4 ≤ (st t₂).1 := by
      have ht₂_eq : t₂ = (t₂ - 1) + 1 := by omega
      have hdir : (sgOscillatingStateSeq c t₂).2 = false := ht₂_spec.2
      dsimp only [st] at ht₂_prev ⊢
      rw [ht₂_eq, sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hdir ⊢
      dsimp only at hdir ⊢
      simp only [ht₂_prev, ↓reduceIte, decide_eq_false_iff_not, not_lt] at hdir ⊢
      exact hdir
    have hstep_bd : ∀ u ∈ Ico t₁ t₂, (st (u + 1)).1 - (st u).1 ≤ c u / 2 := fun u hu ↦ by
      have hu_mem := mem_Ico.mp hu
      have hu_true := h_all_true u hu_mem.1 hu_mem.2
      have hstep : (st (u + 1)).1 - (st u).1 = (c u / 2) * (1 - (st u).1) := by
        dsimp only [st] at hu_true ⊢
        rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
        simp only [hu_true, ↓reduceIte]; ring
      rw [hstep]
      have h0 := (sgOscillatingStateSeq_mem_Icc hc₀ hc₁ u).1
      nlinarith [hc₀ u]
    have htele : (st t₂).1 - (st t₁).1 = ∑ u ∈ Ico t₁ t₂, ((st (u + 1)).1 - (st u).1) := by
      have hsum_eq : ∑ u ∈ Ico t₁ t₂, ((st (u + 1)).1 - (st u).1) =
          (∑ u ∈ range t₂, ((st (u + 1)).1 - (st u).1)) -
            (∑ u ∈ range t₁, ((st (u + 1)).1 - (st u).1)) := by
        rw [← sum_range_add_sum_Ico (fun u ↦ (st (u + 1)).1 - (st u).1) ht₁_lt_t₂.le]
        ring
      rw [hsum_eq, sum_range_sub (fun u ↦ (st u).1) t₂, sum_range_sub (fun u ↦ (st u).1) t₁]
      ring
    have hsum_Ico : 1 ≤ ∑ u ∈ Ico t₁ t₂, (if (st u).2 = true then c u else 0) := by
      have h1 : (1 / 2 : ℝ) ≤ (∑ u ∈ Ico t₁ t₂, c u) / 2 := by
        have h2 : (st t₂).1 - (st t₁).1 ≤ ∑ u ∈ Ico t₁ t₂, c u / 2 := by
          rw [htele]; exact sum_le_sum hstep_bd
        rw [← sum_div] at h2
        linarith
      have h2 : ∑ u ∈ Ico t₁ t₂, c u =
          ∑ u ∈ Ico t₁ t₂, (if (st u).2 = true then c u else 0) :=
        sum_congr rfl fun u hu ↦ by
          have hu_mem := mem_Ico.mp hu
          simp [h_all_true u hu_mem.1 hu_mem.2]
      linarith
    have hdist := hT t₂ (by omega) t₁ (by omega)
    rw [Real.dist_eq] at hdist
    have hsub_eq :
        (∑ t ∈ range t₂, if (st t).2 = true then c t else 0) -
          (∑ t ∈ range t₁, if (st t).2 = true then c t else 0) =
          ∑ t ∈ Ico t₁ t₂, (if (st t).2 = true then c t else 0) := by
      rw [← sum_range_add_sum_Ico (fun t ↦ if (st t).2 = true then c t else 0) ht₁_lt_t₂.le]
      ring
    rw [hsub_eq, abs_of_nonneg (sum_nonneg fun u _ ↦ by split_ifs <;> [exact hc₀ u; exact le_rfl])]
      at hdist
    linarith
  · intro hsum
    have hcauchy : CauchySeq (fun n ↦ ∑ t ∈ range n, if (st t).2 = false then c t else 0) :=
      hsum.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨T, hT⟩ := Metric.cauchySeq_iff.mp hcauchy (1 / 2) (by norm_num)
    obtain ⟨t₀, _, ht₀⟩ := hfreq_true T
    have hex₁ : ∃ k, t₀ ≤ k ∧ (st k).2 = false := by
      obtain ⟨k, hk1, hk2⟩ := hfreq_false t₀; exact ⟨k, hk1, hk2⟩
    let t₁ := Nat.find hex₁
    have ht₁_spec : t₀ ≤ t₁ ∧ (st t₁).2 = false := Nat.find_spec hex₁
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_spec.1 fun h ↦ by
      have h' := ht₁_spec.2
      rw [← h, ht₀] at h'
      exact Bool.false_ne_true h'.symm
    have ht₁_prev : (st (t₁ - 1)).2 = true := by
      have hmin := Nat.find_min hex₁ (show t₁ - 1 < t₁ by omega)
      push Not at hmin
      exact Bool.eq_true_of_not_eq_false (hmin (by omega))
    have hq_t₁ : 3 / 4 ≤ (st t₁).1 := by
      have ht₁_eq : t₁ = (t₁ - 1) + 1 := by omega
      have hdir : (sgOscillatingStateSeq c t₁).2 = false := ht₁_spec.2
      dsimp only [st] at ht₁_prev ⊢
      rw [ht₁_eq, sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hdir ⊢
      dsimp only at hdir ⊢
      simp only [ht₁_prev, ↓reduceIte, decide_eq_false_iff_not, not_lt] at hdir ⊢
      exact hdir
    have hex₂ : ∃ k, t₁ ≤ k ∧ (st k).2 = true := by
      obtain ⟨k, hk1, hk2⟩ := hfreq_true t₁; exact ⟨k, hk1, hk2⟩
    let t₂ := Nat.find hex₂
    have ht₂_spec : t₁ ≤ t₂ ∧ (st t₂).2 = true := Nat.find_spec hex₂
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂_spec.1 fun h ↦ by
      have h' := ht₂_spec.2
      rw [← h, ht₁_spec.2] at h'
      exact Bool.false_ne_true h'
    have h_all_false : ∀ u, t₁ ≤ u → u < t₂ → (st u).2 = false := fun u hu1 hu2 ↦ by
      have hmin := Nat.find_min hex₂ hu2
      push Not at hmin
      exact Bool.eq_false_of_not_eq_true (hmin hu1)
    have ht₂_prev : (st (t₂ - 1)).2 = false := h_all_false (t₂ - 1) (by omega) (by omega)
    have hq_t₂ : (st t₂).1 ≤ 1 / 4 := by
      have ht₂_eq : t₂ = (t₂ - 1) + 1 := by omega
      have hdir : (sgOscillatingStateSeq c t₂).2 = true := ht₂_spec.2
      dsimp only [st] at ht₂_prev ⊢
      rw [ht₂_eq, sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hdir ⊢
      dsimp only at hdir ⊢
      simp only [ht₂_prev, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdir ⊢
      exact hdir
    have hstep_bd : ∀ u ∈ Ico t₁ t₂, (st u).1 - (st (u + 1)).1 ≤ c u / 2 := fun u hu ↦ by
      have hu_mem := mem_Ico.mp hu
      have hu_false := h_all_false u hu_mem.1 hu_mem.2
      have hstep : (st u).1 - (st (u + 1)).1 = (c u / 2) * (st u).1 := by
        dsimp only [st] at hu_false ⊢
        rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
        simp only [hu_false, Bool.false_eq_true, ↓reduceIte]; ring
      rw [hstep]
      have h1 := (sgOscillatingStateSeq_mem_Icc hc₀ hc₁ u).2
      nlinarith [hc₀ u]
    have htele : (st t₁).1 - (st t₂).1 = ∑ u ∈ Ico t₁ t₂, ((st u).1 - (st (u + 1)).1) := by
      have hneg : ∑ u ∈ Ico t₁ t₂, ((st u).1 - (st (u + 1)).1) =
          -∑ u ∈ Ico t₁ t₂, ((st (u + 1)).1 - (st u).1) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      have hsum_eq : ∑ u ∈ Ico t₁ t₂, ((st (u + 1)).1 - (st u).1) =
          (∑ u ∈ range t₂, ((st (u + 1)).1 - (st u).1)) -
            (∑ u ∈ range t₁, ((st (u + 1)).1 - (st u).1)) := by
        rw [← sum_range_add_sum_Ico (fun u ↦ (st (u + 1)).1 - (st u).1) ht₁_lt_t₂.le]
        ring
      rw [hneg, hsum_eq, sum_range_sub (fun u ↦ (st u).1) t₂, sum_range_sub (fun u ↦ (st u).1) t₁]
      ring
    have hsum_Ico : 1 ≤ ∑ u ∈ Ico t₁ t₂, (if (st u).2 = false then c u else 0) := by
      have h1 : (1 / 2 : ℝ) ≤ (∑ u ∈ Ico t₁ t₂, c u) / 2 := by
        have h2 : (st t₁).1 - (st t₂).1 ≤ ∑ u ∈ Ico t₁ t₂, c u / 2 := by
          rw [htele]; exact sum_le_sum hstep_bd
        rw [← sum_div] at h2
        linarith
      have h2 : ∑ u ∈ Ico t₁ t₂, c u =
          ∑ u ∈ Ico t₁ t₂, (if (st u).2 = false then c u else 0) :=
        sum_congr rfl fun u hu ↦ by
          have hu_mem := mem_Ico.mp hu
          simp [h_all_false u hu_mem.1 hu_mem.2]
      linarith
    have hdist := hT t₂ (by omega) t₁ (by omega)
    rw [Real.dist_eq] at hdist
    have hsub_eq :
        (∑ t ∈ range t₂, if (st t).2 = false then c t else 0) -
          (∑ t ∈ range t₁, if (st t).2 = false then c t else 0) =
          ∑ t ∈ Ico t₁ t₂, (if (st t).2 = false then c t else 0) := by
      rw [← sum_range_add_sum_Ico (fun t ↦ if (st t).2 = false then c t else 0) ht₁_lt_t₂.le]
      ring
    rw [hsub_eq, abs_of_nonneg (sum_nonneg fun u _ ↦ by split_ifs <;> [exact hc₀ u; exact le_rfl])]
      at hdist
    linarith

private lemma sgOscillatingStateSeq_interior
    {c : ℕ → ℝ} (hc0 : c 0 = 1 / 2)
    (hc_pos : ∀ t, 0 ≤ c t) (hc_le : ∀ t ≥ 1, c t ≤ 1 / 3)
    {t : ℕ} (ht : 1 ≤ t) :
    1 / 8 < (sgOscillatingStateSeq c t).1 ∧ (sgOscillatingStateSeq c t).1 < 7 / 8 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [sgOscillatingStateSeq_succ, sgOscillatingStateSeq_zero, sgOscillatingStep_apply]
    simp only [↓reduceIte, hc0]
    norm_num
  | succ k hk ih =>
    have hinv := sgOscillatingStateSeq_dir_invariant c k
    have hck_pos : 0 ≤ c k := hc_pos k
    have hck_le : c k ≤ 1 / 3 := hc_le k hk
    have hmem := sgOscillatingStateSeq_mem_Icc hc_pos
      (fun u ↦ by
        rcases eq_or_ne u 0 with rfl | hu
        · linarith
        · exact (hc_le u (by omega)).trans (by norm_num)) k
    rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply]
    dsimp only
    cases hdir : (sgOscillatingStateSeq c k).2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hgt := hinv.2 hdir
      have heq : (1 - c k) * (sgOscillatingStateSeq c k).1 +
          c k * (0 + 1 / 2 * (sgOscillatingStateSeq c k).1) =
          (1 - c k / 2) * (sgOscillatingStateSeq c k).1 := by ring
      rw [heq]
      constructor <;> nlinarith
    · have hlt := hinv.1 hdir
      have heq : (1 - c k) * (sgOscillatingStateSeq c k).1 +
          c k * (1 / 2 + 1 / 2 * (sgOscillatingStateSeq c k).1) =
          (1 - c k / 2) * (sgOscillatingStateSeq c k).1 + c k / 2 := by ring
      rw [heq]
      constructor <;> nlinarith

/-- On a two-player discounted stochastic game with $S = \mathrm{Unit}$, $A_1 = \mathrm{Unit}$,
$A_2 = \mathrm{Bool}$, $\gamma_1 = \gamma_2 = 1/2$, transition kernel $P \equiv 1$, and stage
rewards $r_1((), (), \mathrm{false}) = 0$, $r_1((), (), \mathrm{true}) = 1/2$, $r_2 \equiv 0$, for
any step-size sequence $c_t \in [0, 1]$ satisfying $\sum_{t=0}^\infty c_t = \infty$ and
$\sum_{t=0}^\infty c_t^2 < \infty$, there exists an opponent action trajectory
$b_t : \mathbb{N} \to \mathrm{Bool}$ such that both players select optimal pure policies
$\pi_t^i \in \mathcal{M}^i(\overline{Q}_t^i)$, the iterates satisfy $\|\overline{Q}_t^1\| \le 1$
and $\sum_{t=0}^\infty \|\overline{Q}_{t+1}^1 - \overline{Q}_t^1\|^2 < \infty$, yet
$\overline{Q}_t^1((), ())$ oscillates indefinitely and does not converge as $t \to \infty$. -/
private lemma sgOscillatingStateSeq_not_tendsto
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1) (hc_div : ¬ Summable c) :
    ¬ ∃ q_lim : ℝ, Tendsto (fun t ↦ (sgOscillatingStateSeq c t).1) atTop (nhds q_lim) := by
  rintro ⟨q_lim, hlim⟩
  let st := sgOscillatingStateSeq c
  obtain ⟨h_not_ev_true, h_not_ev_false⟩ :=
    sgOscillatingStateSeq_not_ev_true_or_false hc₀ hc₁ hc_div
  by_cases hql : q_lim < 1 / 2
  · have hev_lt : ∀ᶠ t in atTop, (st t).1 < 3 / 4 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    rw [eventually_atTop] at hev_lt
    rcases hev_lt with ⟨T₀, hT₀⟩
    have h_switch : ∃ T ≥ T₀, (st T).2 = true := by
      by_contra! h_all_false
      exact h_not_ev_false (eventually_atTop.mpr ⟨T₀, fun t ht ↦
        Bool.eq_false_of_not_eq_true (h_all_false t ht)⟩)
    rcases h_switch with ⟨T, _, hdirT⟩
    have h_stay_true : ∀ t ≥ T, (st t).2 = true := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hdirT
      | succ k hk ih =>
        have hlt : (st (k + 1)).1 < 3 / 4 := hT₀ (k + 1) (by omega)
        dsimp only [st] at ih hlt ⊢
        rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hlt ⊢
        dsimp only at hlt ⊢
        simp only [ih, ↓reduceIte, decide_eq_true_eq] at hlt ⊢
        exact hlt
    exact h_not_ev_true (eventually_atTop.mpr ⟨T, h_stay_true⟩)
  · have hev_gt : ∀ᶠ t in atTop, 1 / 4 < (st t).1 :=
      hlim.eventually (lt_mem_nhds (by linarith))
    rw [eventually_atTop] at hev_gt
    rcases hev_gt with ⟨T₀, hT₀⟩
    have h_switch : ∃ T ≥ T₀, (st T).2 = false := by
      by_contra! h_all_true
      exact h_not_ev_true (eventually_atTop.mpr ⟨T₀, fun t ht ↦
        Bool.eq_true_of_not_eq_false (h_all_true t ht)⟩)
    rcases h_switch with ⟨T, _, hdirT⟩
    have h_stay_false : ∀ t ≥ T, (st t).2 = false := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hdirT
      | succ k hk ih =>
        have hgt : 1 / 4 < (st (k + 1)).1 := hT₀ (k + 1) (by omega)
        dsimp only [st] at ih hgt ⊢
        rw [sgOscillatingStateSeq_succ, sgOscillatingStep_apply] at hgt ⊢
        dsimp only at hgt ⊢
        simp only [ih, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_le] at hgt ⊢
        exact hgt
    exact h_not_ev_false (eventually_atTop.mpr ⟨T, h_stay_false⟩)

theorem exists_oscillating_sgPartialInfoQSeq_under_standing_assumptions
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1)
    (hc_div : ¬ Summable c) (hc_sq : Summable (fun t ↦ c t ^ 2)) :
    let G : TwoPlayerStochasticGame Unit Unit Bool :=
      { r₁ := fun _ _ b ↦ if b then 1 / 2 else 0
        r₂ := fun _ _ _ ↦ 0
        P := fun _ _ _ _ ↦ 1
        γ₁ := 1 / 2
        γ₂ := 1 / 2 }
    let α₁ : ℕ → Unit → Unit → ℝ := fun t _ _ ↦ c t
    let α₂ : ℕ → Unit → Bool → ℝ := fun t _ _ ↦ c t
    let s_traj : ℕ → Unit := fun _ ↦ ()
    let π₁_seq : ℕ → Matrix Unit Unit ℝ := fun _ ↦ sgPurePolicy (fun _ ↦ ())
    let Q₁_0 : Unit → Unit → ℝ := fun _ _ ↦ 0
    let Q₂_0 : Unit → Bool → ℝ := fun _ _ ↦ 0
    ∃ (b_traj : ℕ → Bool),
      let π₂_seq : ℕ → Matrix Unit Bool ℝ := fun t ↦ sgPurePolicy (fun _ ↦ b_traj t)
      let Q₁_seq := sgPartialInfoQSeq G.r₁ G.γ₁ α₁ s_traj b_traj π₁_seq Q₁_0
      let Q₂_seq := sgPartialInfoQSeq G.swap.r₁ G.γ₂ α₂ s_traj (fun _ ↦ ()) π₂_seq Q₂_0
      IsMarkovGameKernel G.P ∧
      (∀ t, π₁_seq t ∈ sgTableOptimalMixedStrategies (Q₁_seq t)) ∧
      (∀ t, π₂_seq t ∈ sgTableOptimalMixedStrategies (Q₂_seq t)) ∧
      (∀ t, ‖Q₁_seq t‖ ≤ 1) ∧
      Summable (fun t ↦ ‖Q₁_seq (t + 1) - Q₁_seq t‖ ^ 2) ∧
      ¬ ∃ q_lim : ℝ, Tendsto (fun t ↦ Q₁_seq t () ()) atTop (nhds q_lim) := by
  intro G α₁ α₂ s_traj π₁_seq Q₁_0 Q₂_0
  let st := sgOscillatingStateSeq c
  let b_traj : ℕ → Bool := fun t ↦ (st t).2
  refine ⟨b_traj, ?_⟩
  intro π₂_seq Q₁_seq Q₂_seq
  have hP : IsMarkovGameKernel G.P := by
    rw [isMarkovGameKernel_iff]; intro _ _
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [G]⟩
  have hπ₁_stoch : ∀ t, IsStochasticMatrix (π₁_seq t) := fun _ ↦ isStochasticMatrix_sgPurePolicy _
  have hQ₁_eq_st : ∀ t, Q₁_seq t () () = (st t).1 := fun t ↦ by
    induction t with
    | zero => simp only [Q₁_seq, sgPartialInfoQSeq_zero]; rfl
    | succ t ih =>
      simp only [Q₁_seq, sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply, α₁, G, s_traj,
        π₁_seq, sgMarginalValue_apply, Fintype.univ_punit, sum_singleton, sgPurePolicy_apply,
        ↓reduceIte, one_mul, ih, st, sgOscillatingStateSeq_succ, sgOscillatingStep_apply, b_traj]
  have hQ₂_zero : ∀ t s b, Q₂_seq t s b = 0 := fun t ↦ by
    induction t with
    | zero => intro _ _; simp only [Q₂_seq, sgPartialInfoQSeq_zero]; rfl
    | succ t ih =>
      intro s b
      change sgPartialInfoQUpdate G.swap.r₁ G.γ₂ (α₂ t) (s_traj (t + 1)) () (π₂_seq t)
        (Q₂_seq t) s b = 0
      simp [sgPartialInfoQUpdate_apply, sgMarginalValue_apply, ih, G]
  have hπ₁_opt : ∀ t, π₁_seq t ∈ sgTableOptimalMixedStrategies (Q₁_seq t) := by
    intro t s
    rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
    refine ⟨isProbDist_sgPurePolicy_row _ s, fun a ↦ ?_⟩
    cases s; cases a; simp [π₁_seq, sgMarginalValue_apply, sgPurePolicy_apply]
  have hπ₂_opt : ∀ t, π₂_seq t ∈ sgTableOptimalMixedStrategies (Q₂_seq t) := by
    intro t s
    rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
    exact ⟨isProbDist_sgPurePolicy_row _ s, fun a ↦ by simp [hQ₂_zero t, sgMarginalValue_apply]⟩
  have hC : sgQBoundConst Q₁_0 (1 / 2) G.γ₁ = 1 := by
    have hnorm0 : ‖Q₁_0‖ = 0 := by rw [norm_eq_zero]; rfl
    simp only [sgQBoundConst_apply, hnorm0, G]; norm_num
  have hhr : ∀ s a b, |G.r₁ s a b| ≤ 1 / 2 := by intro _ _ b; cases b <;> norm_num [G]
  have hQ₁_bound : ∀ t, ‖Q₁_seq t‖ ≤ 1 := fun t ↦ by
    rw [← hC]
    exact norm_sgPartialInfoQSeq_le hhr (by norm_num [G]) (by norm_num [G])
      (fun t _ _ ↦ hc₀ t) (fun t _ _ ↦ hc₁ t) s_traj b_traj hπ₁_stoch Q₁_0 t
  have hQ₁_sq : Summable (fun t ↦ ‖Q₁_seq (t + 1) - Q₁_seq t‖ ^ 2) :=
    summable_sq_norm_sgPartialInfoQSeq_succ_sub (by norm_num) hhr
      (by norm_num [G]) (by norm_num [G]) hc₀ hc_sq
      (fun t _ _ ↦ hc₀ t) (fun t _ _ ↦ hc₁ t) (fun _ _ _ ↦ le_rfl) s_traj b_traj hπ₁_stoch Q₁_0
  refine ⟨hP, hπ₁_opt, hπ₂_opt, hQ₁_bound, hQ₁_sq, ?_⟩
  rintro ⟨q_lim, hlim⟩
  simp_rw [hQ₁_eq_st] at hlim
  exact sgOscillatingStateSeq_not_tendsto hc₀ hc₁ hc_div ⟨q_lim, hlim⟩

/-! ### 2. Alternating-opponent counterexample (`lemma:partial_info_convergence2`) -/

/-- In the two-player discounted stochastic game on $S = \mathrm{Unit}$, $A_1 = \mathrm{Unit}$,
$A_2 = \mathrm{Bool}$ with $\gamma_1 = \gamma_2 = 1/2$, $P \equiv 1$,
$r_1((), (), \mathrm{false}) = 0$, $r_1((), (), \mathrm{true}) = 1/2$, and $r_2 \equiv 0$, when
Player 2 alternates optimal pure strategies $b_t = \mathrm{decide}(t \bmod 2 = 1)$, the auxiliary
sequence $\widetilde{Q}_t^1$ satisfies
$(\widetilde{Q}_{2k+2}^1((), ()) - \widetilde{Q}_{2k+1}^1((), ())) -
\frac{1}{2}(\widetilde{Q}_{2k+1}^1((), ()) - \widetilde{Q}_{2k}^1((), ())) = \frac{1}{2}$ for every
$k \in \mathbb{N}$, and consequently $\|\overline{Q}_t^1 - \widetilde{Q}_t^1\| \not\to 0$ for every
partial-information $Q$-learning sequence $\overline{Q}_t^1$ with step sizes $c_t \to 0$. -/
theorem not_tendsto_norm_sub_sgAuxFixedPointSeq_of_alternating_opponent
    {c : ℕ → ℝ} (hc₀ : ∀ t, 0 ≤ c t) (hc₁ : ∀ t, c t ≤ 1)
    (hc_zero : Tendsto c atTop (nhds 0)) (Q₀ : Unit → Unit → ℝ) :
    let G : TwoPlayerStochasticGame Unit Unit Bool :=
      { r₁ := fun _ _ b ↦ if b then 1 / 2 else 0
        r₂ := fun _ _ _ ↦ 0
        P := fun _ _ _ _ ↦ 1
        γ₁ := 1 / 2
        γ₂ := 1 / 2 }
    let α₁ : ℕ → Unit → Unit → ℝ := fun t _ _ ↦ c t
    let s_traj : ℕ → Unit := fun _ ↦ ()
    let b_traj : ℕ → Bool := fun t ↦ decide (t % 2 = 1)
    let π₁_seq : ℕ → Matrix Unit Unit ℝ := fun _ ↦ sgPurePolicy (fun _ ↦ ())
    let π₂_seq : ℕ → Matrix Unit Bool ℝ := fun t ↦ sgPurePolicy (fun _ ↦ b_traj t)
    let Q_bar := sgPartialInfoQSeq G.r₁ G.γ₁ α₁ s_traj b_traj π₁_seq Q₀
    let Q_tilde := sgAuxFixedPointSeq G.P G.r₁ G.γ₁ π₁_seq π₂_seq Q₀
    (∀ k : ℕ,
      (Q_tilde (2 * k + 2) () () - Q_tilde (2 * k + 1) () ()) -
        (1 / 2 : ℝ) * (Q_tilde (2 * k + 1) () () - Q_tilde (2 * k) () ()) = 1 / 2) ∧
    ¬ Tendsto (fun t ↦ ‖Q_bar t - Q_tilde t‖) atTop (nhds 0) := by
  intro G α₁ s_traj b_traj π₁_seq π₂_seq Q_bar Q_tilde
  have h_id : ∀ k : ℕ,
      (Q_tilde (2 * k + 2) () () - Q_tilde (2 * k + 1) () ()) -
        (1 / 2 : ℝ) * (Q_tilde (2 * k + 1) () () - Q_tilde (2 * k) () ()) = 1 / 2 := by
    intro k
    have hb_even : b_traj (2 * k) = false := by simp [b_traj]
    have hb_odd : b_traj (2 * k + 1) = true := by simp [b_traj, Nat.add_mod]
    have hstep1 : Q_tilde (2 * k + 1) () () = (1 / 2 : ℝ) * Q_tilde (2 * k) () () := by
      simp [Q_tilde, sgAuxFixedPointSeq_succ, sgMarginalBellmanOp_apply, G, π₁_seq, π₂_seq,
        sgMarginalValue_apply, sgPurePolicy_apply, hb_even]
    have hstep2 : Q_tilde (2 * k + 2) () () =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * Q_tilde (2 * k + 1) () () := by
      change sgAuxFixedPointSeq G.P G.r₁ G.γ₁ π₁_seq π₂_seq Q₀ ((2 * k + 1) + 1) () () = _
      simp [Q_tilde, sgAuxFixedPointSeq_succ, sgMarginalBellmanOp_apply, G, π₁_seq, π₂_seq,
        sgMarginalValue_apply, sgPurePolicy_apply, hb_odd]
    rw [hstep2, hstep1]; ring
  refine ⟨h_id, fun htrack ↦ ?_⟩
  have hQ_bar_step : Tendsto (fun t ↦ ‖Q_bar (t + 1) - Q_bar t‖) atTop (nhds 0) := by
    have hhr : ∀ s a b, |G.r₁ s a b| ≤ 1 / 2 := by intro _ _ b; cases b <;> norm_num [G]
    have hπ₁_stoch : ∀ t, IsStochasticMatrix (π₁_seq t) := fun _ ↦ isStochasticMatrix_sgPurePolicy _
    let K := (1 / 2 : ℝ) + (1 + G.γ₁) * sgQBoundConst Q₀ (1 / 2) G.γ₁
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_sgPartialInfoQSeq_succ_sub_le (by norm_num) hhr
        (by norm_num [G]) (by norm_num [G]) hc₀
        (fun t _ _ ↦ hc₀ t) (fun t _ _ ↦ hc₁ t) (fun _ _ _ ↦ le_rfl)
        s_traj b_traj hπ₁_stoch Q₀ t) ?_
    simpa only [zero_mul] using hc_zero.mul_const K
  have htilde_step :
      Tendsto (fun t ↦ |Q_tilde (t + 1) () () - Q_tilde t () ()|) atTop (nhds 0) := by
    have hsum_zero : Tendsto (fun t ↦ ‖Q_bar (t + 1) - Q_tilde (t + 1)‖ +
        ‖Q_bar (t + 1) - Q_bar t‖ + ‖Q_bar t - Q_tilde t‖) atTop (nhds 0) := by
      simpa using ((htrack.comp (tendsto_add_atTop_nat 1)).add hQ_bar_step).add htrack
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hsum_zero
    have h1 :
        |Q_tilde (t + 1) () () - Q_bar (t + 1) () ()| ≤ ‖Q_bar (t + 1) - Q_tilde (t + 1)‖ := by
      rw [abs_sub_comm]; exact abs_apply_le_norm_table (Q_bar (t + 1) - Q_tilde (t + 1)) () ()
    have h2 : |Q_bar (t + 1) () () - Q_bar t () ()| ≤ ‖Q_bar (t + 1) - Q_bar t‖ :=
      abs_apply_le_norm_table (Q_bar (t + 1) - Q_bar t) () ()
    have h3 : |Q_bar t () () - Q_tilde t () ()| ≤ ‖Q_bar t - Q_tilde t‖ :=
      abs_apply_le_norm_table (Q_bar t - Q_tilde t) () ()
    have ht1 := abs_sub_le (Q_tilde (t + 1) () ()) (Q_bar (t + 1) () ()) (Q_tilde t () ())
    have ht2 := abs_sub_le (Q_bar (t + 1) () ()) (Q_bar t () ()) (Q_tilde t () ())
    linarith
  have heven : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ hab ↦ by dsimp; omega
  have hodd : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun _ _ hab ↦ by dsimp; omega
  have hcomb : Tendsto (fun k : ℕ ↦
      |Q_tilde (2 * k + 2) () () - Q_tilde (2 * k + 1) () ()| +
        |Q_tilde (2 * k + 1) () () - Q_tilde (2 * k) () ()|) atTop (nhds 0) := by
    simpa using (htilde_step.comp hodd.tendsto_atTop).add (htilde_step.comp heven.tendsto_atTop)
  have hge : ∀ k : ℕ, (1 / 2 : ℝ) ≤
      |Q_tilde (2 * k + 2) () () - Q_tilde (2 * k + 1) () ()| +
        |Q_tilde (2 * k + 1) () () - Q_tilde (2 * k) () ()| := fun k ↦ by
    linarith [h_id k, le_abs_self (Q_tilde (2 * k + 2) () () - Q_tilde (2 * k + 1) () ()),
      neg_le_abs (Q_tilde (2 * k + 1) () () - Q_tilde (2 * k) () ()),
      abs_nonneg (Q_tilde (2 * k + 1) () () - Q_tilde (2 * k) () ())]
  have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto hcomb (Eventually.of_forall hge)
  norm_num at hle

private lemma sgMaxMarginalBellmanOp_eq_sgMarginalBellmanOp_unit {S B : Type*}
    [Fintype S] [Fintype B]
    (P : S → Unit → B → S → ℝ) (r : S → Unit → B → ℝ) (γ : ℝ)
    {π : Matrix S Unit ℝ} (hπ : IsStochasticMatrix π)
    (π_opp : Matrix S B ℝ) (Q : S → Unit → ℝ) :
    sgMaxMarginalBellmanOp P r γ π_opp Q = sgMarginalBellmanOp P r γ π π_opp Q := by
  ext s a
  rw [sgMaxMarginalBellmanOp_apply, sgMarginalBellmanOp_eq_sgMarginalReward_add]
  congr 1; congr 1
  refine sum_congr rfl fun s' _ ↦ ?_
  have hπ1 : π s' () = 1 := by simpa [Fintype.univ_punit] using hπ.row_sum s'
  have hmv : sgMarginalValue (π s') (Q s') = Q s' () := by
    simp [sgMarginalValue_apply, hπ1]
  have hmax : sgMaxMarginalValue (Q s') = Q s' () := by
    simp [sgMaxMarginalValue_apply]
  rw [hmv, hmax]

/-- On the singleton action space $A = \mathrm{Unit}$, the literal $\max_{\pi \in \mathcal{P}(A)}$
auxiliary Bellman sequence `sgMaxAuxFixedPointSeq` coincides with `sgAuxFixedPointSeq` for any
sequence of row-stochastic policies $\pi_t : S \to \mathrm{Unit} \to \mathbb{R}$. -/
theorem sgMaxAuxFixedPointSeq_eq_sgAuxFixedPointSeq_unit {S B : Type*} [Fintype S] [Fintype B]
    (P : S → Unit → B → S → ℝ) (r : S → Unit → B → ℝ) (γ : ℝ)
    {π_seq : ℕ → Matrix S Unit ℝ} (hπ : ∀ t, IsStochasticMatrix (π_seq t))
    (π_opp_seq : ℕ → Matrix S B ℝ) (Q₀ : S → Unit → ℝ) (t : ℕ) :
    sgMaxAuxFixedPointSeq P r γ π_opp_seq Q₀ t =
      sgAuxFixedPointSeq P r γ π_seq π_opp_seq Q₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sgMaxAuxFixedPointSeq_succ, sgAuxFixedPointSeq_succ, ih,
      sgMaxMarginalBellmanOp_eq_sgMarginalBellmanOp_unit P r γ (hπ t)]

/-! ### 3. Public Case-2 refutations under full `IsPartialInfoGameProcess` hypotheses -/

private noncomputable def sgOscGame : TwoPlayerStochasticGame Unit Unit Bool where
  r₁ := fun _ _ b ↦ if b then 1 / 2 else 0
  r₂ := fun _ _ _ ↦ 0
  P := fun _ _ _ _ ↦ 1
  γ₁ := 1 / 2
  γ₂ := 1 / 2

private lemma sgOscGame_r₁_le (s a : Unit) (b : Bool) : |sgOscGame.r₁ s a b| ≤ 1 / 2 := by
  cases b <;> norm_num [sgOscGame]

private lemma sgOscGame_reward_bd (s a : Unit) (b : Bool) :
    |sgOscGame.r₁ s a b| ≤ 1 ∧ |sgOscGame.r₂ s a b| ≤ 1 :=
  ⟨(sgOscGame_r₁_le s a b).trans (by norm_num), by norm_num [sgOscGame]⟩

private noncomputable def sgOscStepSize (t : ℕ) : ℝ := 1 / ((t : ℝ) + 2)

private lemma sgOscStepSize_nonneg (t : ℕ) : 0 ≤ sgOscStepSize t := by
  dsimp [sgOscStepSize]; positivity

private lemma sgOscStepSize_le_one (t : ℕ) : sgOscStepSize t ≤ 1 := by
  dsimp [sgOscStepSize]
  have ht : (1 : ℝ) ≤ (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  exact (div_le_one (by positivity)).mpr ht

private lemma sgOscStepSize_le_third {t : ℕ} (ht : 1 ≤ t) : sgOscStepSize t ≤ 1 / 3 := by
  dsimp [sgOscStepSize]
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

private lemma harmonic_not_summable : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
  have h := (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast
  refine fun hs ↦ h (hs.congr fun k ↦ ?_)
  simp [Nat.cast_add]

private lemma harmonic_shift2_not_summable : ¬ Summable sgOscStepSize := by
  have h := (summable_nat_add_iff 2).not.mpr Real.not_summable_one_div_natCast
  refine fun hs ↦ h (hs.congr fun t ↦ ?_)
  simp [sgOscStepSize, Nat.cast_add]

private lemma harmonic_shift2_sq_summable : Summable (fun t : ℕ ↦ sgOscStepSize t ^ 2) := by
  have hpow : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable (fun t : ℕ ↦ 1 / ((t + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr hpow
  refine hshift.congr fun t ↦ ?_
  simp [sgOscStepSize, one_div, inv_pow, Nat.cast_add]

private lemma isPartialInfoGameProcess_unit_unit_bool
    (a₂_traj_fn : ℕ → Bool)
    (hdiv_true : ¬ Summable (fun t ↦ if a₂_traj_fn t = true then sgOscStepSize t else 0))
    (hdiv_false : ¬ Summable (fun t ↦ if a₂_traj_fn t = false then sgOscStepSize t else 0)) :
    let s_traj : ℕ → Unit → Unit := fun _ _ ↦ ()
    let a₁_traj : ℕ → Unit → Unit := fun _ _ ↦ ()
    let a₂_traj : ℕ → Unit → Bool := fun t _ ↦ a₂_traj_fn t
    let π₁_seq : ℕ → Unit → Matrix Unit Unit ℝ := fun _ _ ↦ sgPurePolicy (fun _ ↦ ())
    let π₂_seq : ℕ → Unit → Matrix Unit Bool ℝ := fun t _ ↦ sgPurePolicy (fun _ ↦ a₂_traj_fn t)
    let Q₁_0 : Unit → Unit → ℝ := fun _ _ ↦ 0
    let Q₂_0 : Unit → Bool → ℝ := fun _ _ ↦ 0
    IsPartialInfoGameProcess sgOscGame (Measure.dirac ())
      s_traj a₁_traj a₂_traj π₁_seq π₂_seq sgOscStepSize Q₁_0 Q₂_0 := by
  intro s_traj a₁_traj a₂_traj π₁_seq π₂_seq Q₁_0 Q₂_0
  have hP : IsMarkovGameKernel sgOscGame.P := by
    rw [isMarkovGameKernel_iff]; intro _ _
    exact ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp [sgOscGame]⟩
  have hc_bd : ∀ t, 0 < sgOscStepSize t ∧ sgOscStepSize t < 1 := fun t ↦ by
    have ht : (1 : ℝ) < (t : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    exact ⟨by dsimp [sgOscStepSize]; positivity,
      by dsimp [sgOscStepSize]; exact (div_lt_one (by positivity)).mpr ht⟩
  have hQ₂_zero : ∀ t (ω : Unit) s b,
      sgPartialInfoQSeq sgOscGame.swap.r₁ sgOscGame.γ₂
        (fun u ↦ sgStepSize sgOscStepSize (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u)
        (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) (fun u ↦ π₂_seq u ω) Q₂_0 t s b = 0 := by
    intro t ω
    have hω : ω = () := rfl
    subst hω
    induction t with
    | zero => intro _ _; rw [sgPartialInfoQSeq_zero]
    | succ t ih =>
      intro s b
      rw [sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply, sgMarginalValue_apply]
      simp only [ih, mul_zero, TwoPlayerStochasticGame.swap_r₁]
      simp [sgOscGame]
  have hdiv₁ : ∀ s a₁,
      ¬ Summable (fun t ↦
        sgStepSize sgOscStepSize (fun k ↦ s_traj k ()) (fun k ↦ a₁_traj k ()) t s a₁) := by
    intro s a₁ hsum
    refine harmonic_shift2_not_summable (hsum.congr fun t ↦ ?_)
    cases s; cases a₁
    simp [sgStepSize_apply, s_traj, a₁_traj]
  have hdiv₂ : ∀ s a₂,
      ¬ Summable (fun t ↦
        sgStepSize sgOscStepSize (fun k ↦ s_traj k ()) (fun k ↦ a₂_traj k ()) t s a₂) := by
    intro s a₂ hsum
    cases s; cases a₂
    · exact hdiv_false (hsum.congr fun t ↦ by
        rw [sgStepSize_apply]; simp [s_traj, a₂_traj])
    · exact hdiv_true (hsum.congr fun t ↦ by
        rw [sgStepSize_apply]; simp [s_traj, a₂_traj])
  rw [isPartialInfoGameProcess_iff]
  refine ⟨inferInstance, hP, by norm_num [sgOscGame], by norm_num [sgOscGame],
    by norm_num [sgOscGame], by norm_num [sgOscGame], hc_bd, harmonic_shift2_sq_summable,
    fun _ _ ↦ .of_discrete, fun _ _ ↦ .of_discrete, fun _ _ ↦ .of_discrete,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω
    constructor
    · intro s
      rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      refine ⟨isProbDist_sgPurePolicy_row _ s, fun a ↦ ?_⟩
      cases s; cases a; simp [π₁_seq, sgMarginalValue_apply, sgPurePolicy_apply]
    · intro s
      rw [mem_sgOptimalMixedStrategies_iff_forall_pure]
      exact ⟨isProbDist_sgPurePolicy_row _ s, fun a ↦ by
        simp [hQ₂_zero t ω, sgMarginalValue_apply]⟩
  · exact Filter.Eventually.of_forall fun _ ↦ ⟨hdiv₁, hdiv₂⟩
  · intro _ _ _ _; constructor <;> rfl
  · intro t ω₀ a₁ a₂
    dsimp only
    cases ω₀; cases a₁
    have hE : {ω : Unit | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
        sgHistPrefix s_traj a₁_traj a₂_traj t ()} = Set.univ := by
      ext ω; cases ω; simp
    rw [hE]
    by_cases ha : a₂_traj t () = a₂
    · have hA : {ω : Unit | a₁_traj t ω = () ∧ a₂_traj t ω = a₂} = Set.univ := by
        ext ω; cases ω; simp [a₁_traj, ha]
      rw [hA, Set.univ_inter, Measure.dirac_apply_of_mem (Set.mem_univ ())]
      simp [π₁_seq, π₂_seq, sgPurePolicy_apply, ha, a₂_traj, s_traj]
    · have hA : {ω : Unit | a₁_traj t ω = () ∧ a₂_traj t ω = a₂} = ∅ := by
        ext ω; cases ω; simp [a₁_traj, ha]
      rw [hA, Set.inter_empty, measure_empty, Measure.dirac_apply_of_mem (Set.mem_univ ())]
      simp [π₁_seq, π₂_seq, sgPurePolicy_apply, Ne.symm ha, a₂_traj, s_traj]
  · intro t ω₀ a₁ a₂ s'
    dsimp only
    cases ω₀; cases a₁; cases s'
    have hE : {ω : Unit | sgHistPrefix s_traj a₁_traj a₂_traj t ω =
        sgHistPrefix s_traj a₁_traj a₂_traj t ()} = Set.univ := by
      ext ω; cases ω; simp
    rw [hE]
    by_cases ha : a₂_traj t () = a₂
    · have hA : {ω : Unit | a₁_traj t ω = () ∧ a₂_traj t ω = a₂} = Set.univ := by
        ext ω; cases ω; simp [a₁_traj, ha]
      have hAS : {ω : Unit | a₁_traj t ω = () ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = ()} =
          Set.univ := by
        ext ω; cases ω; simp [a₁_traj, s_traj, ha]
      rw [hA, hAS, Set.univ_inter, Measure.dirac_apply_of_mem (Set.mem_univ ())]
      simp [sgOscGame]
    · have hA : {ω : Unit | a₁_traj t ω = () ∧ a₂_traj t ω = a₂} = ∅ := by
        ext ω; cases ω; simp [a₁_traj, ha]
      have hAS : {ω : Unit | a₁_traj t ω = () ∧ a₂_traj t ω = a₂ ∧ s_traj (t + 1) ω = ()} =
          ∅ := by
        ext ω; cases ω; simp [a₁_traj, ha]
      rw [hA, hAS, Set.inter_empty, measure_empty, zero_mul]

private lemma isPartialInfoGameProcess_oscillating :
    let st := sgOscillatingStateSeq sgOscStepSize
    IsPartialInfoGameProcess sgOscGame (Measure.dirac ())
      (fun _ _ ↦ ()) (fun _ _ ↦ ()) (fun t _ ↦ (st t).2)
      (fun _ _ ↦ sgPurePolicy (fun _ ↦ ()))
      (fun t _ ↦ sgPurePolicy (fun _ ↦ (st t).2))
      sgOscStepSize (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  obtain ⟨hdiv_true, hdiv_false⟩ := sgOscillatingStateSeq_not_summable_true_false
    sgOscStepSize_nonneg sgOscStepSize_le_one harmonic_shift2_not_summable
  exact isPartialInfoGameProcess_unit_unit_bool
    (fun t ↦ (sgOscillatingStateSeq sgOscStepSize t).2) hdiv_true hdiv_false

private lemma sgPartialInfoQSeq_osc_eq_st (t : ℕ) :
    let st := sgOscillatingStateSeq sgOscStepSize
    sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁
      (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u)
      (fun _ ↦ ()) (fun u ↦ (st u).2) (fun _ ↦ sgPurePolicy (fun _ ↦ ()))
      (fun _ _ ↦ 0) t () () = (st t).1 := by
  intro st
  induction t with
  | zero => rw [sgPartialInfoQSeq_zero]; simp [st]
  | succ t ih =>
    have hα : sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) t () () =
        sgOscStepSize t := by
      simp [sgStepSize_apply]
    rw [sgPartialInfoQSeq_succ, sgPartialInfoQUpdate_apply, sgMarginalValue_apply,
      Fintype.univ_punit, sum_singleton, sgPurePolicy_apply]
    simp only [↓reduceIte, one_mul, hα, ih]
    simp only [sgOscGame, st, sgOscillatingStateSeq_succ, sgOscillatingStep_apply]

private lemma not_exists_tendsto_osc_Q₁ :
    let st := sgOscillatingStateSeq sgOscStepSize
    ¬ ∃ Q_inf : Unit → Unit → ℝ,
      Tendsto (sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁
        (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u)
        (fun _ ↦ ()) (fun u ↦ (st u).2) (fun _ ↦ sgPurePolicy (fun _ ↦ ()))
        (fun _ _ ↦ 0)) atTop (nhds Q_inf) := by
  rintro st ⟨Q_inf, hlim⟩
  have hpt := ((continuous_apply ()).comp (continuous_apply ())).tendsto Q_inf |>.comp hlim
  have hlim_pt : Tendsto (fun t ↦ (st t).1) atTop (nhds (Q_inf () ())) :=
    hpt.congr fun t ↦ sgPartialInfoQSeq_osc_eq_st t
  exact sgOscillatingStateSeq_not_tendsto sgOscStepSize_nonneg sgOscStepSize_le_one
    harmonic_shift2_not_summable ⟨Q_inf () (), hlim_pt⟩

/-- **Case-2 Refutation of Lemma 3.1, Part 1 (`\label{lemma:partial_info_convergence1}`,
`main.tex` lines 371–397)**: under all standing hypotheses (`IsPartialInfoGameProcess`, bounded
rewards $|r^i| \le 1$, and Robbins–Monro step sizes $c_t = 1/(t+2)$ with $\sum_t \alpha_t^i(s, a) =
\infty$ for every state-action pair), the partial-information $Q$-learning iterates satisfy
$\|\overline{Q}_t^1\| \le 1$ and $\sum_{t=0}^\infty \|\overline{Q}_{t+1}^1 - \overline{Q}_t^1\|^2 <
\infty$, yet $\overline{Q}_t^1$ does not converge to any limit matrix $\overline{Q}_\infty^1$. -/
theorem refutes_lemma_partial_info_convergence1 :
    ∃ (G : TwoPlayerStochasticGame Unit Unit Bool) (μ : Measure Unit)
      (s_traj : ℕ → Unit → Unit) (a₁_traj : ℕ → Unit → Unit) (a₂_traj : ℕ → Unit → Bool)
      (π₁_seq : ℕ → Unit → Matrix Unit Unit ℝ) (π₂_seq : ℕ → Unit → Matrix Unit Bool ℝ)
      (c : ℕ → ℝ) (Q₁_0 : Unit → Unit → ℝ) (Q₂_0 : Unit → Bool → ℝ),
      IsPartialInfoGameProcess G μ s_traj a₁_traj a₂_traj π₁_seq π₂_seq c Q₁_0 Q₂_0 ∧
      (∀ s a₁ a₂, |G.r₁ s a₁ a₂| ≤ 1 ∧ |G.r₂ s a₁ a₂| ≤ 1) ∧
      (∀ᵐ ω ∂μ,
        let Q₁ := sgPartialInfoQSeq G.r₁ G.γ₁
          (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
          (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0
        (∀ t, ‖Q₁ t‖ ≤ 1) ∧
        Summable (fun t ↦ ‖Q₁ (t + 1) - Q₁ t‖ ^ 2) ∧
        ¬ ∃ Q_inf : Unit → Unit → ℝ, Tendsto Q₁ atTop (nhds Q_inf)) := by
  let st := sgOscillatingStateSeq sgOscStepSize
  refine ⟨sgOscGame, Measure.dirac (), fun _ _ ↦ (), fun _ _ ↦ (), fun t _ ↦ (st t).2,
    fun _ _ ↦ sgPurePolicy (fun _ ↦ ()), fun t _ ↦ sgPurePolicy (fun _ ↦ (st t).2),
    sgOscStepSize, fun _ _ ↦ 0, fun _ _ ↦ 0,
    isPartialInfoGameProcess_oscillating, sgOscGame_reward_bd, ?_⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  cases ω
  dsimp only
  have hα_pt : ∀ t s a₁,
      sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) t s a₁ = sgOscStepSize t := by
    intro t s a₁; cases s; cases a₁; simp [sgStepSize_apply]
  have hπ₁_stoch : ∀ _ : ℕ, IsStochasticMatrix (sgPurePolicy (fun _ : Unit ↦ ())) :=
    fun _ ↦ isStochasticMatrix_sgPurePolicy _
  have hC : sgQBoundConst (fun _ _ : Unit ↦ (0 : ℝ)) (1 / 2) sgOscGame.γ₁ = 1 := by
    have hnorm0 : ‖(fun _ _ : Unit ↦ (0 : ℝ))‖ = 0 := by rw [norm_eq_zero]; rfl
    simp only [sgQBoundConst_apply, hnorm0, sgOscGame]; norm_num
  have hQ₁_bd : ∀ t,
      ‖sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁
        (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u)
        (fun _ ↦ ()) (fun u ↦ (st u).2) (fun _ ↦ sgPurePolicy (fun _ ↦ ()))
        (fun _ _ ↦ 0) t‖ ≤ 1 := fun t ↦ by
    rw [← hC]
    exact norm_sgPartialInfoQSeq_le sgOscGame_r₁_le (by norm_num [sgOscGame])
      (by norm_num [sgOscGame])
      (fun t s a₁ ↦ by rw [hα_pt]; exact sgOscStepSize_nonneg t)
      (fun t s a₁ ↦ by rw [hα_pt]; exact sgOscStepSize_le_one t)
      (fun _ ↦ ()) (fun u ↦ (st u).2) hπ₁_stoch (fun _ _ ↦ 0) t
  have hQ₁_sq :
      Summable (fun t ↦
        ‖sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁
          (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u)
          (fun _ ↦ ()) (fun u ↦ (st u).2) (fun _ ↦ sgPurePolicy (fun _ ↦ ()))
          (fun _ _ ↦ 0) (t + 1) -
        sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁
          (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u)
          (fun _ ↦ ()) (fun u ↦ (st u).2) (fun _ ↦ sgPurePolicy (fun _ ↦ ()))
          (fun _ _ ↦ 0) t‖ ^ 2) :=
    summable_sq_norm_sgPartialInfoQSeq_succ_sub (by norm_num) sgOscGame_r₁_le
      (by norm_num [sgOscGame]) (by norm_num [sgOscGame]) sgOscStepSize_nonneg
      harmonic_shift2_sq_summable
      (fun t s a₁ ↦ by rw [hα_pt]; exact sgOscStepSize_nonneg t)
      (fun t s a₁ ↦ by rw [hα_pt]; exact sgOscStepSize_le_one t)
      (fun t s a₁ ↦ (hα_pt t s a₁).le)
      (fun _ ↦ ()) (fun u ↦ (st u).2) hπ₁_stoch (fun _ _ ↦ 0)
  exact ⟨hQ₁_bd, hQ₁_sq, not_exists_tendsto_osc_Q₁⟩

/-- **Case-2 Refutation of Lemma 3.2 (`\label{lemma:partial_info_convergence2}`,
`main.tex` lines 415–442)**: under all standing hypotheses (`IsPartialInfoGameProcess`, bounded
rewards $|r^i| \le 1$, and Robbins–Monro step sizes $c_t = 1/(t+2)$ with $\sum_t \alpha_t^i(s, a) =
\infty$ for every state-action pair), when Player 2 alternates optimal pure strategies at even and
odd steps, neither the policy-evaluated auxiliary sequence `sgAuxFixedPointSeq` nor the literal
$\max_{\pi \in \mathcal{P}(A^1)}$ auxiliary sequence `sgMaxAuxFixedPointSeq` from
`\eqref{eq:fixed_point_t}` satisfies $\|\overline{Q}_t^1 - \widetilde{Q}_t^1\| \to 0$. -/
theorem refutes_lemma_partial_info_convergence2 :
    ∃ (G : TwoPlayerStochasticGame Unit Unit Bool) (μ : Measure Unit)
      (s_traj : ℕ → Unit → Unit) (a₁_traj : ℕ → Unit → Unit) (a₂_traj : ℕ → Unit → Bool)
      (π₁_seq : ℕ → Unit → Matrix Unit Unit ℝ) (π₂_seq : ℕ → Unit → Matrix Unit Bool ℝ)
      (c : ℕ → ℝ) (Q₁_0 : Unit → Unit → ℝ) (Q₂_0 : Unit → Bool → ℝ),
      IsPartialInfoGameProcess G μ s_traj a₁_traj a₂_traj π₁_seq π₂_seq c Q₁_0 Q₂_0 ∧
      (∀ s a₁ a₂, |G.r₁ s a₁ a₂| ≤ 1 ∧ |G.r₂ s a₁ a₂| ≤ 1) ∧
      (∀ᵐ ω ∂μ,
        let Q₁ := sgPartialInfoQSeq G.r₁ G.γ₁
          (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
          (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0
        let Q_tilde := sgAuxFixedPointSeq G.P G.r₁ G.γ₁
          (fun u ↦ π₁_seq u ω) (fun u ↦ π₂_seq u ω) Q₁_0
        let Q_tilde_max := sgMaxAuxFixedPointSeq G.P G.r₁ G.γ₁ (fun u ↦ π₂_seq u ω) Q₁_0
        ¬ Tendsto (fun t ↦ ‖Q₁ t - Q_tilde t‖) atTop (nhds 0) ∧
        ¬ Tendsto (fun t ↦ ‖Q₁ t - Q_tilde_max t‖) atTop (nhds 0)) := by
  have hc_zero : Tendsto sgOscStepSize atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun t ↦
        (one_div ((t : ℝ) + 2)).symm
  let a₂_traj_fn : ℕ → Bool := fun t ↦ decide (t % 2 = 1)
  have hdiv_true :
      ¬ Summable (fun t ↦ if a₂_traj_fn t = true then sgOscStepSize t else 0) := by
    intro hsum
    have hsub : Summable (fun k : ℕ ↦
        if a₂_traj_fn (2 * k + 1) = true then sgOscStepSize (2 * k + 1) else 0) :=
      hsum.comp_injective fun _ _ hab ↦ by omega
    have hle : ∀ k : ℕ, (1 / 3 : ℝ) * (1 / ((k : ℝ) + 1)) ≤
        if a₂_traj_fn (2 * k + 1) = true then sgOscStepSize (2 * k + 1) else 0 := by
      intro k
      have hodd : a₂_traj_fn (2 * k + 1) = true := by simp [a₂_traj_fn, Nat.add_mod]
      simp only [hodd, ↓reduceIte, sgOscStepSize]
      have hden_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) + 2 := by positivity
      have hden_le : ((2 * k + 1 : ℕ) : ℝ) + 2 ≤ 3 * ((k : ℝ) + 1) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le hden_pos hden_le
    have hcomp : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) * (1 / ((k : ℝ) + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsub
    exact harmonic_not_summable ((hcomp.mul_left 3).congr fun k ↦ by ring)
  have hdiv_false :
      ¬ Summable (fun t ↦ if a₂_traj_fn t = false then sgOscStepSize t else 0) := by
    intro hsum
    have hsub : Summable (fun k : ℕ ↦
        if a₂_traj_fn (2 * k) = false then sgOscStepSize (2 * k) else 0) :=
      hsum.comp_injective fun _ _ hab ↦ by omega
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1))) =
        fun k : ℕ ↦ if a₂_traj_fn (2 * k) = false then sgOscStepSize (2 * k) else 0 := by
      ext k
      have hev : a₂_traj_fn (2 * k) = false := by simp [a₂_traj_fn]
      simp only [hev, ↓reduceIte, sgOscStepSize]
      push_cast; field_simp
    exact harmonic_not_summable (((heq ▸ hsub).mul_left 2).congr fun k ↦ by ring)
  refine ⟨sgOscGame, Measure.dirac (), fun _ _ ↦ (), fun _ _ ↦ (), fun t _ ↦ a₂_traj_fn t,
    fun _ _ ↦ sgPurePolicy (fun _ ↦ ()), fun t _ ↦ sgPurePolicy (fun _ ↦ a₂_traj_fn t),
    sgOscStepSize, fun _ _ ↦ 0, fun _ _ ↦ 0,
    isPartialInfoGameProcess_unit_unit_bool a₂_traj_fn hdiv_true hdiv_false,
    sgOscGame_reward_bd, ?_⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  cases ω
  dsimp only
  have hα_eq :
      (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u) =
        fun u _ _ ↦ sgOscStepSize u := by
    funext u s a₁; cases s; cases a₁; simp [sgStepSize_apply]
  have hnot := (not_tendsto_norm_sub_sgAuxFixedPointSeq_of_alternating_opponent
    sgOscStepSize_nonneg sgOscStepSize_le_one hc_zero (fun _ _ ↦ 0)).2
  have hQ₁_match :
      sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁
          (fun u ↦ sgStepSize sgOscStepSize (fun _ ↦ ()) (fun _ ↦ ()) u)
          (fun _ ↦ ()) a₂_traj_fn (fun _ ↦ sgPurePolicy (fun _ ↦ ())) (fun _ _ ↦ 0) =
        sgPartialInfoQSeq sgOscGame.r₁ sgOscGame.γ₁ (fun t _ _ ↦ sgOscStepSize t)
          (fun _ ↦ ()) a₂_traj_fn (fun _ ↦ sgPurePolicy (fun _ ↦ ())) (fun _ _ ↦ 0) := by
    rw [hα_eq]
  have hQ_tilde_max_eq :
      sgMaxAuxFixedPointSeq sgOscGame.P sgOscGame.r₁ sgOscGame.γ₁
          (fun u ↦ sgPurePolicy (fun _ ↦ a₂_traj_fn u)) (fun _ _ ↦ 0) =
        sgAuxFixedPointSeq sgOscGame.P sgOscGame.r₁ sgOscGame.γ₁
          (fun _ ↦ sgPurePolicy (fun _ ↦ ()))
          (fun u ↦ sgPurePolicy (fun _ ↦ a₂_traj_fn u)) (fun _ _ ↦ 0) := by
    funext t
    exact sgMaxAuxFixedPointSeq_eq_sgAuxFixedPointSeq_unit
      sgOscGame.P sgOscGame.r₁ sgOscGame.γ₁
      (fun _ ↦ isStochasticMatrix_sgPurePolicy _) _ _ t
  refine ⟨?_, ?_⟩
  · rw [hQ₁_match]; simpa only [sgOscGame, a₂_traj_fn] using hnot
  · rw [hQ_tilde_max_eq, hQ₁_match]; simpa only [sgOscGame, a₂_traj_fn] using hnot

/-- **Case-2 Refutation of Theorem 3.1 (`\label{thm:partial_info_convergence}`,
`main.tex` lines 444–473)**: under all standing hypotheses (`IsPartialInfoGameProcess`, bounded
rewards $|r^i| \le 1$, and Robbins–Monro step sizes $c_t = 1/(t+2)$ with $\sum_t \alpha_t^i(s, a) =
\infty$ for every state-action pair), the oscillating partial-information $Q$-learning process
almost surely fails both full convergence ($\overline{Q}_t^1$ has no limit) and subsequential
fixed-point convergence (no strictly increasing subsequence $\varphi$ exists along which
$(\overline{Q}_{\varphi(\ell)}^1, \overline{Q}_{\varphi(\ell)}^2, \overline{\pi}_{\varphi(\ell)}^1,
\overline{\pi}_{\varphi(\ell)}^2)$ converges to any `IsMarginalQFixedPoint`). -/
theorem refutes_thm_partial_info_convergence :
    ∃ (G : TwoPlayerStochasticGame Unit Unit Bool) (μ : Measure Unit)
      (s_traj : ℕ → Unit → Unit) (a₁_traj : ℕ → Unit → Unit) (a₂_traj : ℕ → Unit → Bool)
      (π₁_seq : ℕ → Unit → Matrix Unit Unit ℝ) (π₂_seq : ℕ → Unit → Matrix Unit Bool ℝ)
      (c : ℕ → ℝ) (Q₁_0 : Unit → Unit → ℝ) (Q₂_0 : Unit → Bool → ℝ),
      IsPartialInfoGameProcess G μ s_traj a₁_traj a₂_traj π₁_seq π₂_seq c Q₁_0 Q₂_0 ∧
      (∀ s a₁ a₂, |G.r₁ s a₁ a₂| ≤ 1 ∧ |G.r₂ s a₁ a₂| ≤ 1) ∧
      (∀ᵐ ω ∂μ,
        let Q₁ := sgPartialInfoQSeq G.r₁ G.γ₁
          (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₁_traj k ω) u)
          (fun u ↦ s_traj u ω) (fun u ↦ a₂_traj u ω) (fun u ↦ π₁_seq u ω) Q₁_0
        let Q₂ := sgPartialInfoQSeq G.swap.r₁ G.γ₂
          (fun u ↦ sgStepSize c (fun k ↦ s_traj k ω) (fun k ↦ a₂_traj k ω) u)
          (fun u ↦ s_traj u ω) (fun u ↦ a₁_traj u ω) (fun u ↦ π₂_seq u ω) Q₂_0
        (¬ ∃ Q_inf : Unit → Unit → ℝ, Tendsto Q₁ atTop (nhds Q_inf)) ∧
        (¬ ∃ (φ : ℕ → ℕ) (Q_inf₁ : Unit → Unit → ℝ) (Q_inf₂ : Unit → Bool → ℝ)
            (π_inf₁ : Matrix Unit Unit ℝ) (π_inf₂ : Matrix Unit Bool ℝ),
          StrictMono φ ∧
          Tendsto (Q₁ ∘ φ) atTop (nhds Q_inf₁) ∧
          Tendsto (Q₂ ∘ φ) atTop (nhds Q_inf₂) ∧
          Tendsto ((fun t ↦ π₁_seq t ω) ∘ φ) atTop (nhds π_inf₁) ∧
          Tendsto ((fun t ↦ π₂_seq t ω) ∘ φ) atTop (nhds π_inf₂) ∧
          IsMarginalQFixedPoint G Q_inf₁ Q_inf₂ π_inf₁ π_inf₂)) := by
  let st := sgOscillatingStateSeq sgOscStepSize
  refine ⟨sgOscGame, Measure.dirac (), fun _ _ ↦ (), fun _ _ ↦ (), fun t _ ↦ (st t).2,
    fun _ _ ↦ sgPurePolicy (fun _ ↦ ()), fun t _ ↦ sgPurePolicy (fun _ ↦ (st t).2),
    sgOscStepSize, fun _ _ ↦ 0, fun _ _ ↦ 0,
    isPartialInfoGameProcess_oscillating, sgOscGame_reward_bd, ?_⟩
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  cases ω
  dsimp only
  refine ⟨not_exists_tendsto_osc_Q₁, ?_⟩
  rintro ⟨φ, Q_inf₁, _, π_inf₁, π_inf₂, hφ, hQ₁, _, _, hπ₂, hfp⟩
  have hπ₂_eval : Continuous (fun M : Matrix Unit Bool ℝ ↦ M () true) :=
    (continuous_apply true).comp
      (continuous_apply () : Continuous (fun M : Matrix Unit Bool ℝ ↦ M ()))
  have hπ₂_true :
      Tendsto (fun ℓ ↦ sgPurePolicy (fun _ ↦ (st (φ ℓ)).2) () true)
        atTop (nhds (π_inf₂ () true)) :=
    (hπ₂_eval.tendsto π_inf₂).comp hπ₂
  have hclosed : IsClosed ({0, 1} : Set ℝ) :=
    (Set.toFinite ({0, 1} : Set ℝ)).isClosed
  have hπ₂_mem : π_inf₂ () true ∈ ({0, 1} : Set ℝ) := by
    refine hclosed.mem_of_tendsto hπ₂_true (Eventually.of_forall fun ℓ ↦ ?_)
    rw [sgPurePolicy_apply]
    cases (st (φ ℓ)).2 <;> simp
  rcases hfp with ⟨hQ₁_fp, _, hπ₁_opt, hπ₂_opt⟩
  have hπ₁_stoch := isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies hπ₁_opt
  have hπ₂_stoch := isStochasticMatrix_of_mem_sgTableOptimalMixedStrategies hπ₂_opt
  have hπ₁_one : π_inf₁ () () = 1 := by
    simpa [Fintype.univ_punit] using hπ₁_stoch.row_sum ()
  have hπ₂_sum : π_inf₂ () true + π_inf₂ () false = 1 := by
    simpa [Fintype.sum_bool] using hπ₂_stoch.row_sum ()
  have hbell := hQ₁_fp () ()
  simp only [sgMarginalBellmanOp_apply, Fintype.sum_bool, Fintype.univ_punit,
    sum_singleton, sgMarginalValue_apply, hπ₁_one, one_mul, sgOscGame, ↓reduceIte,
    Bool.false_eq_true, zero_add] at hbell
  have hbell' : Q_inf₁ () () =
      (1 / 2 : ℝ) * π_inf₂ () true +
        (1 / 2 : ℝ) * Q_inf₁ () () * (π_inf₂ () true + π_inf₂ () false) := by
    calc Q_inf₁ () ()
        = (1 / 2 + 1 / 2 * Q_inf₁ () ()) * π_inf₂ () true +
            1 / 2 * Q_inf₁ () () * π_inf₂ () false := hbell
      _ = (1 / 2 : ℝ) * π_inf₂ () true +
            (1 / 2 : ℝ) * Q_inf₁ () () * (π_inf₂ () true + π_inf₂ () false) := by ring
  rw [hπ₂_sum, mul_one] at hbell'
  have hQ_eq_π₂ : Q_inf₁ () () = π_inf₂ () true := by linarith
  have hc0 : sgOscStepSize 0 = 1 / 2 := by simp [sgOscStepSize]
  have hQ₁_eval : Continuous (fun Q : Unit → Unit → ℝ ↦ Q () ()) :=
    (continuous_apply ()).comp
      (continuous_apply () : Continuous (fun Q : Unit → Unit → ℝ ↦ Q ()))
  have hQ₁_pt := (hQ₁_eval.tendsto Q_inf₁).comp hQ₁
  have hQ₁_lb : 1 / 8 ≤ Q_inf₁ () () := by
    refine ge_of_tendsto hQ₁_pt (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    rw [sgPartialInfoQSeq_osc_eq_st (φ ℓ)]
    exact (sgOscillatingStateSeq_interior hc0 sgOscStepSize_nonneg
      (fun _ ht ↦ sgOscStepSize_le_third ht) (hℓ.trans (hφ.id_le ℓ))).1.le
  have hQ₁_ub : Q_inf₁ () () ≤ 7 / 8 := by
    refine le_of_tendsto hQ₁_pt (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    rw [sgPartialInfoQSeq_osc_eq_st (φ ℓ)]
    exact (sgOscillatingStateSeq_interior hc0 sgOscStepSize_nonneg
      (fun _ ht ↦ sgOscStepSize_le_third ht) (hℓ.trans (hφ.id_le ℓ))).2.le
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hπ₂_mem
  rcases hπ₂_mem with h0 | h1 <;> linarith

end Papers.arxiv_2302_10830
