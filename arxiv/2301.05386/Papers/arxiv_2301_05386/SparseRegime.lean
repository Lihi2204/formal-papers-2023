module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05386.SparseIsolatedEdges

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Robust Domination in the Sparse Regime: Theorem 2(a)

This module formalizes Theorem 2(a) ( (a), Section 3) of Ghurumuruhan Ganesan,
*Robust Domination in Random Graphs* (`arXiv:2301.05386`), building on the isolated-edge first and
second moment bounds imported from `Papers.arxiv_2301_05386.SparseIsolatedEdges`:

- **Finite and asymptotic counterexamples (`counterexample_theorem2a_finite`,
  `counterexample_theorem2a_asymptotic`)**: showing that `4 * γ(G \ H) / (n^2 p)` does not converge
  to `1` when `n p → 0` and `n^2 p → ∞` (because isolated edges reduce `γ(G \ H)` by `1` per edge,
  so `γ(G \ H) ≈ n - n^2 p / 2`).
- **Sharp repaired convergence in probability (`theorem2a_repaired`)**: proving that
  `2 * (n - γ(G \ H(n))) / (n^2 * p(n)) → 1` in probability whenever `n * p(n) → 0`,
  `n^2 * p(n) → ∞`, and either `H(n).maxDegree / n → 0` or
  `H(n).edgeFinset.card / (n^3 * p(n)) → 0`.

## Main declarations

- `Papers.arxiv_2301_05386.counterexample_theorem2a_finite`: deterministic `n = 4` counterexample
  showing `|4 * γ(G \ ⊥) / (n^2 p) - 1| ≥ 3 / 2` everywhere at `p = 1 / 10`.
- `Papers.arxiv_2301_05386.counterexample_theorem2a_asymptotic`: asymptotic counterexample with
  `p(n) = n^(-3/2)` and `H(n) = ⊥` where `4 * γ(G \ H(n)) / (n^2 * p(n))` diverges to `+∞` in
  probability.
- `Papers.arxiv_2301_05386.theorem2a_repaired`: sharp repaired Theorem 2(a) establishing
  `2 * (n - γ(G \ H(n))) / (n^2 * p(n)) → 1` in probability under either `Δ(n) = o(n)` or
  `m(n) = o(n^3 * p(n))`.

## Source correspondence

- `rob_dom_rev2.tex` (`arXiv:2301.05386`), Section 3
  (, lines 596–682):
  - Theorem 2(a) ( (a)): `counterexample_theorem2a_finite`,
    `counterexample_theorem2a_asymptotic`, `theorem2a_repaired`.

## Formalization Notes

See `README.md#formalization-notes` for the scaling discrepancy in Theorem 2(a)
(`4 * Γ_n / (n^2 p) → 1` vs. `2 * (n - Γ_n) / (n^2 p) → 1`).
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### Theorem 2(a) counterexamples and sharp repaired theorem ( (a)) -/

section Theorem2a

/-- Finite counterexample to Theorem 2(a) ( (a)): on `n = 4` vertices with
`p = 1 / 10` and `H = ⊥`, `γ(G \ H) ≥ 1` holds deterministically, so
`|4 * γ(G \ H) / (n^2 p) - 1| ≥ 3 / 2` everywhere and the `ε = 1` event has probability `0`. -/
theorem counterexample_theorem2a_finite :
    let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    (G(Fin 4, p)).real {G : SimpleGraph (Fin 4) |
      |4 * ((G \ (⊥ : SimpleGraph (Fin 4))).dominationNumber : ℝ) / ((4 : ℝ) ^ 2 * (p : ℝ)) - 1| <
        1} = 0 := by
  intro p
  have hemp :
      {G : SimpleGraph (Fin 4) |
        |4 * ((G \ (⊥ : SimpleGraph (Fin 4))).dominationNumber : ℝ) /
          ((4 : ℝ) ^ 2 * (p : ℝ)) - 1| < 1} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have h1 : (1 : ℝ) ≤ ((G \ (⊥ : SimpleGraph (Fin 4))).dominationNumber : ℝ) := by
      exact_mod_cast (G \ (⊥ : SimpleGraph (Fin 4))).one_le_dominationNumber_of_nonempty
    have hval : (5 / 2 : ℝ) ≤
        4 * ((G \ (⊥ : SimpleGraph (Fin 4))).dominationNumber : ℝ) / ((4 : ℝ) ^ 2 * (p : ℝ)) := by
      have hp : (p : ℝ) = 1 / 10 := rfl
      rw [hp]
      simp only [sdiff_bot] at h1
      norm_num
      linarith
    exact le_trans (by linarith) (le_abs_self _)
  rw [hemp, measureReal_empty]

/-- Asymptotic counterexample to Theorem 2(a) ( (a)): for `p(n) = n^(-3/2)` and
`H(n) = ⊥`, we have `n * p(n) → 0` and `n^2 * p(n) → ∞`, yet `4 * γ(G \ H(n)) / (n^2 * p(n))`
diverges to `+∞` in probability (since `γ(G) ≥ n - |E(G)| = n - O(n^{1/2})`), so the concentration
probability around `1` tends to `0` for every `ε > 0`. -/
theorem counterexample_theorem2a_asymptotic :
    let p : ℕ → unitInterval := fun n ↦
      ⟨if 2 ≤ n then (n : ℝ) ^ (-3 / 2 : ℝ) else 0,
        by
          split_ifs
          · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
          · exact le_rfl,
        by
          split_ifs with hn
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hn1 (by norm_num)).trans_eq
              (Real.one_rpow _)
          · norm_num⟩
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop ∧
    ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          |4 * ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
            ((n : ℝ) ^ 2 * (p n : ℝ)) - 1| < ε})
        Filter.atTop (nhds 0) := by
  intro p
  have hnp_eq : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * (p n : ℝ) = (n : ℝ) ^ (-1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_val : (p n : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := ite_eq_left hn
    rw [hp_val]
    calc (n : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-3 / 2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-1 / 2 : ℝ) := by norm_num
  have hn2p_eq : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 * (p n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_val : (p n : ℝ) = (n : ℝ) ^ (-3 / 2 : ℝ) := ite_eq_left hn
    rw [hp_val]
    calc (n : ℝ) ^ 2 * (n : ℝ) ^ (-3 / 2 : ℝ)
        = (n : ℝ) ^ ((2 : ℕ) : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ ((2 : ℝ) + (-3 / 2 : ℝ)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hnp_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' (hnp_eq.mono fun _ h ↦ by dsimp; rw [h]; norm_num)
  have hn2p_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' (hn2p_eq.mono fun _ h ↦ h.symm)
  refine ⟨hnp_lim, hn2p_lim, fun {ε} hε ↦ ?_⟩
  have hhalf_atTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        |4 * ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
          ((n : ℝ) ^ 2 * (p n : ℝ)) - 1| < ε} ≤
      2 * Real.exp (-1 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 4, hn2p_eq,
      hhalf_atTop.eventually_gt_atTop (1 + ε),
      hnp_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with
      n hn4 hn2p hgt hnp_small
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsqrt_pos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hsub :
        {G : SimpleGraph (Fin n) |
          |4 * ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
            ((n : ℝ) ^ 2 * (p n : ℝ)) - 1| < ε} ⊆
        {G : SimpleGraph (Fin n) |
          (p n : ℝ) * (n.choose 2 : ℝ) ≤
            |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)|} := by
      classical
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      have hdom_ge : (n : ℝ) / 2 < ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) →
          False := fun hdom ↦ by
        have h1 : 2 * (n : ℝ) / ((n : ℝ) ^ 2 * (p n : ℝ)) <
            4 * ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
              ((n : ℝ) ^ 2 * (p n : ℝ)) :=
          div_lt_div_of_pos_right (by linarith) (by linarith)
        have h2 : 2 * (n : ℝ) / ((n : ℝ) ^ 2 * (p n : ℝ)) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hn2p]
          have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc 2 * (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
              = (2 * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) := by
                rw [mul_assoc, hsq]
            _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := mul_div_cancel_right₀ _ hsqrt_pos.ne'
        have := (abs_lt.mp hG).2
        linarith
      have hdom_le : ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) ≤ (n : ℝ) / 2 :=
        le_of_not_gt hdom_ge
      have hcard_ge : n - G.edgeFinset.card ≤ G.dominationNumber := by
        have h := card_sub_card_edgeFinset_le_dominationNumber G
        rwa [Fintype.card_fin] at h
      have hdom_eq : (G \ (⊥ : SimpleGraph (Fin n))).dominationNumber = G.dominationNumber := by
        simp
      have hedge_ge : (n : ℝ) / 2 ≤ (G.edgeSet.ncard : ℝ) := by
        have hcast : (n : ℝ) - (G.edgeFinset.card : ℝ) ≤ (G.dominationNumber : ℝ) := by
          by_cases hle : G.edgeFinset.card ≤ n
          · exact_mod_cast hcard_ge
          · push Not at hle
            have : (n : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hle.le
            linarith [show (0 : ℝ) ≤ (G.dominationNumber : ℝ) from Nat.cast_nonneg _]
        have hncard : (G.edgeFinset.card : ℝ) = (G.edgeSet.ncard : ℝ) := by
          rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
        rw [hdom_eq] at hdom_le
        linarith
      have hmean_le : (p n : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) / 4 := by
        have hchoose_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast Nat.choose_le_pow n 2
        have h1 : (p n : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 * (p n : ℝ) := by
          nlinarith [(p n).2.1]
        have h2 : (n : ℝ) ^ 2 * (p n : ℝ) ≤ (n : ℝ) / 4 := by
          have : (n : ℝ) * (p n : ℝ) < 1 / 4 := hnp_small
          nlinarith
        linarith
      exact le_trans (by linarith) (le_abs_self _)
    have hchernoff := measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial
      (hasLaw_edgeSet_ncard_binomialRandom (Fin n) (p n)) zero_le_one le_rfl
    rw [Fintype.card_fin] at hchernoff
    norm_num at hchernoff
    rw [show (-1 / 4 : ℝ) * ((p n : ℝ) * (n.choose 2 : ℝ)) =
      -(1 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))) by ring]
    exact (measureReal_mono hsub).trans hchernoff
  have hmean_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose 2 : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_
      (hn2p_lim.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) two_ne_zero,
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
      nlinarith
    calc (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (p n : ℝ))
        = (p n : ℝ) * ((n : ℝ) ^ 2 / 4) := by ring
      _ ≤ (p n : ℝ) * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hchoose_ge (p n).2.1
  have hexp_zero :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-1 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))))
        Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-1 / 4 : ℝ) < 0) hmean_atTop)
    simpa using h1.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound_ev

private lemma tendsto_sdiff_dominationNumber_lower_tail
    {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    {q : ℕ → unitInterval}
    {H' : ∀ n : ℕ, SimpleGraph (Fin (m n))} [∀ n, DecidableRel (H' n).Adj]
    (hmq : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (q n : ℝ)) Filter.atTop (nhds 0))
    (hm2q : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * (q n : ℝ)) Filter.atTop Filter.atTop)
    {r₀ ε' : ℝ} (hr₀0 : 0 < r₀) (hr₀_add : r₀ + 2 * ε' < 1)
    (hε'0 : 0 < ε') (hε'1 : ε' < 1 / 4)
    (hΔ_ev : ∀ᶠ n : ℕ in Filter.atTop, ((H' n).maxDegree : ℝ) ≤ (r₀ / 2) * (m n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin (m n), q n)).real {G : SimpleGraph (Fin (m n)) |
        (m n : ℝ) - ((G \ H' n).dominationNumber : ℝ) <
          ((m n : ℝ) ^ 2 * (q n : ℝ) / 2) * (1 - r₀ - 2 * ε')})
      Filter.atTop (nhds 0) := by
  classical
  obtain ⟨C, δ, N₀, hC0, hδ0, hsec⟩ :=
    isolatedEdgeFinset_sdiff_second_moment_lower hr₀0 hr₀_add le_rfl hε'0 hε'1
  have hm_cast : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin (m n), q n)).real {G : SimpleGraph (Fin (m n)) |
        (m n : ℝ) - ((G \ H' n).dominationNumber : ℝ) <
          ((m n : ℝ) ^ 2 * (q n : ℝ) / 2) * (1 - r₀ - 2 * ε')} ≤
      C / ((m n : ℝ) ^ 2 * (q n : ℝ)) := by
    filter_upwards [hm.eventually_ge_atTop N₀, hm_cast.eventually_gt_atTop (2 / r₀), hΔ_ev,
      hmq.eventually (Metric.ball_mem_nhds 0 hδ0), hm2q.eventually_gt_atTop 0] with
      n hnN₀ hm_gt hΔ_le hmq_ball hm2q_pos
    have hΔ_cond : ((H' n).maxDegree : ℝ) ≤ r₀ * (m n : ℝ) - 1 := by
      have := (div_lt_iff₀ hr₀0).mp hm_gt
      linarith
    have hmq_cond : |(m n : ℝ) * (q n : ℝ) - 0| ≤ δ := by
      rw [Real.dist_eq] at hmq_ball
      exact hmq_ball.le
    have hprob := hsec (m n) (q n) (H' n) hnN₀ hΔ_cond hmq_cond hm2q_pos
    simp only [mul_zero, zero_mul, Real.exp_zero, sub_self, mul_one] at hprob
    have hsub :
        {G : SimpleGraph (Fin (m n)) |
          ((m n : ℝ) ^ 2 * (q n : ℝ) / 2) * (1 - r₀ - 2 * ε') ≤
            (isolatedEdgeCard (G \ H' n) : ℝ)} ⊆
        {G : SimpleGraph (Fin (m n)) |
          ((m n : ℝ) ^ 2 * (q n : ℝ) / 2) * (1 - r₀ - 2 * ε') ≤
            (m n : ℝ) - ((G \ H' n).dominationNumber : ℝ)} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      have h1 := dominationNumber_le_card_sub_isolatedEdgeFinset_card (G \ H' n)
      rw [Fintype.card_fin, ← isolatedEdgeCard_eq_card] at h1
      have h2 : isolatedEdgeCard (G \ H' n) ≤ m n := by
        rw [isolatedEdgeCard_eq_card]
        exact (isolatedEdgeFinset_card_le_dominationNumber (G \ H' n)).trans
          ((G \ H' n).dominationNumber_le_card.trans_eq (Fintype.card_fin (m n)))
      have hdom_nat : (G \ H' n).dominationNumber + isolatedEdgeCard (G \ H' n) ≤ m n :=
        (Nat.le_sub_iff_add_le h2).mp h1
      have hdom_real :
          ((G \ H' n).dominationNumber : ℝ) + (isolatedEdgeCard (G \ H' n) : ℝ) ≤ (m n : ℝ) := by
        exact_mod_cast hdom_nat
      linarith
    have hcompl :
        {G : SimpleGraph (Fin (m n)) |
          ((m n : ℝ) ^ 2 * (q n : ℝ) / 2) * (1 - r₀ - 2 * ε') ≤
            (m n : ℝ) - ((G \ H' n).dominationNumber : ℝ)} =
        {G : SimpleGraph (Fin (m n)) |
          (m n : ℝ) - ((G \ H' n).dominationNumber : ℝ) <
            ((m n : ℝ) ^ 2 * (q n : ℝ) / 2) * (1 - r₀ - 2 * ε')}ᶜ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    have hmono := hprob.trans (measureReal_mono hsub)
    rw [hcompl, measureReal_compl_of_prob _ (Set.toFinite _).measurableSet] at hmono
    linarith
  have hdiv_zero :
      Filter.Tendsto (fun n : ℕ ↦ C / ((m n : ℝ) ^ 2 * (q n : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hm2q
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_ev

private lemma maxDegree_comap_le_of_injective {k n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {f : Fin k → Fin n} (hf : Function.Injective f)
    [DecidableRel (H.comap f).Adj] {B : ℝ} (hB : 0 ≤ B)
    (hdeg : ∀ i : Fin k, (H.degree (f i) : ℝ) ≤ B) :
    ((H.comap f).maxDegree : ℝ) ≤ B := by
  have hle : (H.comap f).maxDegree ≤ Nat.floor B := by
    refine (H.comap f).maxDegree_le_of_forall_degree_le _ fun i ↦ ?_
    have hcard_le : (H.comap f).degree i ≤ H.degree (f i) := by
      rw [← (H.comap f).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      have himg : ((H.comap f).neighborFinset i).image f ⊆ H.neighborFinset (f i) := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        rw [SimpleGraph.mem_neighborFinset] at hj ⊢
        exact hj
      calc ((H.comap f).neighborFinset i).card
          = (((H.comap f).neighborFinset i).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
        _ ≤ (H.neighborFinset (f i)).card := Finset.card_le_card himg
    exact Nat.le_floor ((Nat.cast_le.mpr hcard_le).trans (hdeg i))
  exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB)

/-- **Sharp repaired Theorem 2(a) ( (a))**: if `n * p(n) → 0`, `n^2 * p(n) → ∞`,
and either `H(n).maxDegree / n → 0` or `H(n).edgeFinset.card / (n^3 * p(n)) → 0`, then
`2 * (n - γ(G \ H(n))) / (n^2 * p(n))` converges to `1` in probability. -/
theorem theorem2a_repaired {p : ℕ → unitInterval}
    {H : ∀ n : ℕ, SimpleGraph (Fin n)} [∀ n, DecidableRel (H n).Adj]
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0))
    (hn2p : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hH : Filter.Tendsto (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun n : ℕ ↦ ((H n).edgeFinset.card : ℝ) / ((n : ℝ) ^ 3 * (p n : ℝ)))
        Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ε ≤ |2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) /
          ((n : ℝ) ^ 2 * (p n : ℝ)) - 1|})
      Filter.atTop (nhds 0) := by
  classical
  let η : ℝ := min (ε / 2) 1
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_right _ _
  have hupper_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 + ε / 2) <
          (n : ℝ) - ((G \ H n).dominationNumber : ℝ)} ≤
      2 * Real.exp (-η ^ 2 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))) := by
    filter_upwards [hn2p.eventually_gt_atTop 0] with n hn2p_pos
    have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hn2p_pos (by positivity)
    have hsub :
        {G : SimpleGraph (Fin n) |
          ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 + ε / 2) <
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ)} ⊆
        {G : SimpleGraph (Fin n) |
          η * ((p n : ℝ) * (n.choose 2 : ℝ)) ≤
            |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)|} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      have hcard_ge : n - (G \ H n).dominationNumber ≤ (G \ H n).edgeFinset.card := by
        have := card_sub_card_edgeFinset_le_dominationNumber (G \ H n)
        rw [Fintype.card_fin] at this
        omega
      have hdom_le_n : ((G \ H n).dominationNumber : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (G \ H n).dominationNumber_le_card.trans_eq (Fintype.card_fin n)
      have hedge_le : (n : ℝ) - ((G \ H n).dominationNumber : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
        have h1 : ((n - (G \ H n).dominationNumber : ℕ) : ℝ) ≤ ((G \ H n).edgeFinset.card : ℝ) := by
          exact_mod_cast hcard_ge
        rw [Nat.cast_sub (by exact_mod_cast hdom_le_n)] at h1
        have h2 : ((G \ H n).edgeFinset.card : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
          rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
          exact Nat.cast_le.mpr (Set.ncard_le_ncard
            (SimpleGraph.edgeSet_mono (sdiff_le : G \ H n ≤ G)) (Set.toFinite _))
        linarith
      have hchoose_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        rw [Nat.choose_two_right]
        have : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n * (n - 1) : ℕ) / (2 : ℝ) :=
          Nat.cast_div_le
        push_cast at this
        have : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        nlinarith
      have hmean_le : (p n : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 * (p n : ℝ) / 2 := by
        nlinarith [hp_pos]
      have hη_le : η ≤ ε / 2 := min_le_left _ _
      exact le_trans (by nlinarith) (le_abs_self _)
    have hchernoff := measureReal_abs_sub_mul_ge_le_of_hasLaw_binomial
      (hasLaw_edgeSet_ncard_binomialRandom (Fin n) (p n)) hη0.le hη1
    rw [Fintype.card_fin] at hchernoff
    exact (measureReal_mono hsub).trans hchernoff
  have hmean_atTop :
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n.choose 2 : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' _ ?_ (hn2p.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn4
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
      rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) two_ne_zero,
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
      nlinarith
    calc (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (p n : ℝ))
        = (p n : ℝ) * ((n : ℝ) ^ 2 / 4) := by ring
      _ ≤ (p n : ℝ) * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hchoose_ge (p n).2.1
  have hupper_zero :
      Filter.Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 + ε / 2) <
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ)})
        Filter.atTop (nhds 0) := by
    have hexp_zero :
        Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-η ^ 2 / 4 * ((p n : ℝ) * (n.choose 2 : ℝ))))
          Filter.atTop (nhds 0) := by
      have h1 := Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith [hη0] : -η ^ 2 / 4 < 0) hmean_atTop)
      simpa using h1.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hupper_ev
  have hlower_zero :
      Filter.Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
            ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)})
        Filter.atTop (nhds 0) := by
    rcases hH with hΔ | hm
    · let r₀ : ℝ := min (1 / 4) (ε / 8)
      have hr₀0 : 0 < r₀ := lt_min (by norm_num) (by linarith)
      let ε' : ℝ := min (ε / 8) (1 / 8)
      have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
      have hε'1 : ε' < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hr₀_add : r₀ + 2 * ε' < 1 := by
        have h1 : r₀ ≤ 1 / 4 := min_le_left _ _
        have h2 : ε' ≤ 1 / 8 := min_le_right _ _
        linarith
      have hΔ_ev : ∀ᶠ n : ℕ in Filter.atTop, ((H n).maxDegree : ℝ) ≤ (r₀ / 2) * (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1,
          hΔ.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < r₀ / 2))] with n hn1 hΔ_lt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        exact ((div_lt_iff₀ hn_pos).mp hΔ_lt).le
      have hbase := tendsto_sdiff_dominationNumber_lower_tail tendsto_id hnp hn2p
        hr₀0 hr₀_add hε'0 hε'1 hΔ_ev
      have hmono_ev : ∀ᶠ n : ℕ in Filter.atTop,
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
              ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)} ≤
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
              ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - r₀ - 2 * ε')} := by
        filter_upwards [hn2p.eventually_gt_atTop 0] with n hn2p_pos
        refine measureReal_mono fun G hG ↦ ?_
        rw [Set.mem_ofPred_eq] at hG ⊢
        have hr₀_le : r₀ ≤ ε / 8 := min_le_right _ _
        have hε'_le : ε' ≤ ε / 8 := min_le_left _ _
        have hfac : 1 - ε / 2 ≤ 1 - r₀ - 2 * ε' := by linarith
        have hmul : ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2) ≤
            ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - r₀ - 2 * ε') :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
        exact hG.trans_le hmul
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hmono_ev
    · let r₀ : ℝ := min (1 / 4) (ε / 16)
      have hr₀0 : 0 < r₀ := lt_min (by norm_num) (by linarith)
      let ε' : ℝ := min (ε / 16) (1 / 8)
      have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
      have hε'1 : ε' < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hr₀_add : r₀ + 2 * ε' < 1 := by
        have h1 : r₀ ≤ 1 / 4 := min_le_left _ _
        have h2 : ε' ≤ 1 / 8 := min_le_right _ _
        linarith
      let δ : ℝ := r₀ / 4
      have hδ0 : 0 < δ := by positivity
      let Q : ∀ n : ℕ, Finset (Fin n) := fun n ↦
        Finset.univ.filter fun v : Fin n ↦ ((H n).degree v : ℝ) ≤ δ * (n : ℝ)
      let m : ℕ → ℕ := fun n ↦ (Q n).card
      let e : ∀ n : ℕ, Fin (m n) ≃ Q n := fun n ↦ (Q n).equivFin.symm
      let H' : ∀ n : ℕ, SimpleGraph (Fin (m n)) := fun n ↦ (H n).comap (Subtype.val ∘ e n)
      have hb_le_ev : ∀ᶠ n : ℕ in Filter.atTop,
          ((Finset.univ \ Q n).card : ℝ) / (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
        have hscaled := hm.const_mul (2 / δ)
        filter_upwards [Filter.eventually_ge_atTop 1, hn2p.eventually_gt_atTop 0,
          hscaled.eventually (gt_mem_nhds (by linarith : (2 / δ) * 0 < 1))] with
          n hn1 hn2p_pos hsc_lt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hn2p_pos (by positivity)
        have hsdiff_eq :
            Finset.univ \ Q n =
              Finset.univ.filter fun v : Fin n ↦ δ * (n : ℝ) < ((H n).degree v : ℝ) := by
          ext v; simp [Q]
        have hmarkov := card_filter_degree_gt_mul_le_two_mul_edgeFinset (H n) (mul_pos hδ0 hn_pos)
        rw [← hsdiff_eq] at hmarkov
        have hident :
            2 * ((H n).edgeFinset.card : ℝ) / (δ * (n : ℝ)) =
              ((2 / δ) * (((H n).edgeFinset.card : ℝ) / ((n : ℝ) ^ 3 * (p n : ℝ)))) *
                ((n : ℝ) ^ 2 * (p n : ℝ)) := by
          field_simp [hδ0.ne', hn_pos.ne', hp_pos.ne']
        have hb_bound : ((Finset.univ \ Q n).card : ℝ) ≤ (n : ℝ) ^ 2 * (p n : ℝ) := by
          rw [hident] at hmarkov
          nlinarith [hn2p_pos.le]
        rw [div_le_iff₀ hn_pos]
        linarith
      have hb_div_zero :
          Filter.Tendsto (fun n : ℕ ↦ ((Finset.univ \ Q n).card : ℝ) / (n : ℝ))
            Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnp
          (Eventually.of_forall fun _ ↦ by positivity) hb_le_ev
      have hm_div_one :
          Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
        have hsub_tendsto :
            Filter.Tendsto (fun n : ℕ ↦ 1 - ((Finset.univ \ Q n).card : ℝ) / (n : ℝ))
              Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hb_div_zero
        refine hsub_tendsto.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hsum_nat : m n + (Finset.univ \ Q n).card = n := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q n))
          rw [Finset.card_univ, Fintype.card_fin] at h1
          dsimp only [m]
          omega
        have hsum_real : (m n : ℝ) + ((Finset.univ \ Q n).card : ℝ) = (n : ℝ) := by
          exact_mod_cast hsum_nat
        field_simp [hn_pos.ne']
        linarith
      have hm_half_ev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) * (n : ℝ) ≤ (m n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1,
          hm_div_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn1 hgt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        exact ((lt_div_iff₀ hn_pos).mp hgt).le
      have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hm_half_ev
        refine ⟨max N₀ (2 * b), fun n hn ↦ ?_⟩
        have h1 := hN₀ n ((le_max_left _ _).trans hn)
        have h2 : 2 * b ≤ n := (le_max_right _ _).trans hn
        have h2r : (2 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        have hbr : (b : ℝ) ≤ (m n : ℝ) := by linarith
        exact Nat.cast_le.mp hbr
      have hmp : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnp
          (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
          (Eventually.of_forall fun n ↦ ?_)
        have hm_le_n : (m n : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Q n)).trans_eq (Fintype.card_fin n)
        exact mul_le_mul_of_nonneg_right hm_le_n (p n).2.1
      have hm2p :
          Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_mono' _ ?_
          (hn2p.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
        filter_upwards [hm_half_ev] with n hhalf
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsq : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ (m n : ℝ) ^ 2 := by nlinarith
        calc (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * (p n : ℝ))
            = ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * (p n : ℝ) := by ring
          _ ≤ (m n : ℝ) ^ 2 * (p n : ℝ) := mul_le_mul_of_nonneg_right hsq (p n).2.1
      have hΔ'_ev : ∀ᶠ n : ℕ in Filter.atTop,
          ((H' n).maxDegree : ℝ) ≤ (r₀ / 2) * (m n : ℝ) := by
        filter_upwards [hm_half_ev] with n hhalf
        have hdeg_le : ∀ i : Fin (m n),
            ((H n).degree ((Subtype.val ∘ e n) i) : ℝ) ≤ δ * (n : ℝ) := fun i ↦
          (Finset.mem_filter.mp ((e n i).2)).2
        have hmax := maxDegree_comap_le_of_injective (H n)
          (Subtype.val_injective.comp (e n).injective) (by positivity) hdeg_le
        dsimp only [H', δ] at hmax ⊢
        nlinarith
      have hsub_lim := tendsto_sdiff_dominationNumber_lower_tail hm_atTop hmp hm2p
        hr₀0 hr₀_add hε'0 hε'1 hΔ'_ev
      let c : ℝ := max (1 / 2) (1 - ε / 16)
      have hc1 : c < 1 := max_lt (by norm_num) (by linarith)
      have hdom_ev : ∀ᶠ n : ℕ in Filter.atTop,
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
              ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)} ≤
          (G(Fin (m n), p n)).real {G' : SimpleGraph (Fin (m n)) |
            (m n : ℝ) - ((G' \ H' n).dominationNumber : ℝ) <
              ((m n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - r₀ - 2 * ε')} := by
        filter_upwards [Filter.eventually_ge_atTop 1, hm_div_one.eventually (lt_mem_nhds hc1),
          hn2p.eventually_gt_atTop 0] with n hn1 hc_lt hn2p_pos
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hc_mul : c * (n : ℝ) ≤ (m n : ℝ) := ((lt_div_iff₀ hn_pos).mp hc_lt).le
        have hr₀_le : r₀ ≤ ε / 16 := min_le_right _ _
        have hε'_le : ε' ≤ ε / 16 := min_le_left _ _
        have hfac1 : 1 - 3 * ε / 16 ≤ 1 - r₀ - 2 * ε' := by linarith
        have hfac_pos : 0 < 1 - r₀ - 2 * ε' := by linarith
        have hconst_le : 1 - ε / 2 ≤ c ^ 2 * (1 - r₀ - 2 * ε') := by
          by_cases hε8 : 8 ≤ ε
          · have hc_nonneg : 0 ≤ c := by positivity
            have h0 : 1 - ε / 2 ≤ 0 := by linarith
            exact h0.trans (mul_nonneg (sq_nonneg c) hfac_pos.le)
          · have hc_ge : 1 - ε / 16 ≤ c := le_max_right _ _
            have hc_nonneg : 0 ≤ c := by linarith
            have hc_sq : 1 - ε / 8 ≤ c ^ 2 := by nlinarith
            nlinarith [sq_nonneg ε]
        have hthr_le :
            ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2) ≤
              ((m n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - r₀ - 2 * ε') := by
          have hc_nonneg : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
          have hcn_nonneg : 0 ≤ c * (n : ℝ) := mul_nonneg hc_nonneg hn_pos.le
          have hm_sq : c ^ 2 * (n : ℝ) ^ 2 ≤ (m n : ℝ) ^ 2 := by
            have h1 : (c * (n : ℝ)) ^ 2 ≤ (m n : ℝ) ^ 2 := by nlinarith
            linarith [show c ^ 2 * (n : ℝ) ^ 2 = (c * (n : ℝ)) ^ 2 by ring]
          have hp_half_nonneg : 0 ≤ (p n : ℝ) / 2 * (1 - r₀ - 2 * ε') :=
            mul_nonneg (half_pos (pos_of_mul_pos_right hn2p_pos (by positivity))).le hfac_pos.le
          calc ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)
              ≤ ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (c ^ 2 * (1 - r₀ - 2 * ε')) :=
                mul_le_mul_of_nonneg_left hconst_le (by positivity)
            _ = (c ^ 2 * (n : ℝ) ^ 2) * ((p n : ℝ) / 2 * (1 - r₀ - 2 * ε')) := by ring
            _ ≤ (m n : ℝ) ^ 2 * ((p n : ℝ) / 2 * (1 - r₀ - 2 * ε')) :=
                mul_le_mul_of_nonneg_right hm_sq hp_half_nonneg
            _ = ((m n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - r₀ - 2 * ε') := by ring
        let S : Set (SimpleGraph (Fin (m n))) :=
          {G' : SimpleGraph (Fin (m n)) |
            (m n : ℝ) - ((G' \ H' n).dominationNumber : ℝ) <
              ((m n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - r₀ - 2 * ε')}
        have hsub_pre :
            {G : SimpleGraph (Fin n) |
              (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
                ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)} ⊆
            (SimpleGraph.comap (Subtype.val ∘ e n)) ⁻¹' S := by
          intro G hG
          rw [Set.mem_ofPred_eq] at hG
          rw [Set.mem_preimage]
          dsimp only [S]
          rw [Set.mem_ofPred_eq]
          have hdom_nat := sdiff_dominationNumber_le_comap_add G (H n) (Q n) (e n)
          have hcard_sdiff : (Finset.univ \ Q n).card = n - m n := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin]
          have hm_le_n : m n ≤ n := (Finset.card_le_univ (Q n)).trans_eq (Fintype.card_fin n)
          rw [hcard_sdiff] at hdom_nat
          have hdom_real :
              ((G \ H n).dominationNumber : ℝ) ≤
                ((G.comap (Subtype.val ∘ e n) \ H' n).dominationNumber : ℝ) +
                  ((n : ℝ) - (m n : ℝ)) := by
            have hcast :
                ((G \ H n).dominationNumber : ℝ) ≤
                  ((G.comap (Subtype.val ∘ e n) \ H' n).dominationNumber : ℝ) +
                    ((n - m n : ℕ) : ℝ) := by
              exact_mod_cast hdom_nat
            rwa [Nat.cast_sub hm_le_n] at hcast
          linarith
        have hmap := SimpleGraph.map_comap_binomialRandom
          (Subtype.val_injective.comp (e n).injective) (p n)
        have hpre :
            (G(Fin n, p n)).real ((SimpleGraph.comap (Subtype.val ∘ e n)) ⁻¹' S) =
              (G(Fin (m n), p n)).real S := by
          rw [← hmap, Measure.real_def, Measure.real_def,
            Measure.map_apply (SimpleGraph.measurable_comap _) (Set.toFinite _).measurableSet]
        exact (measureReal_mono hsub_pre).trans_eq hpre
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsub_lim
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) hdom_ev
  have htotal_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ε ≤ |2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) /
          ((n : ℝ) ^ 2 * (p n : ℝ)) - 1|} ≤
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 + ε / 2) <
          (n : ℝ) - ((G \ H n).dominationNumber : ℝ)} +
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
          ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)} := by
    filter_upwards [hn2p.eventually_gt_atTop 0] with n hn2p_pos
    have hsub :
        {G : SimpleGraph (Fin n) |
          ε ≤ |2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) /
            ((n : ℝ) ^ 2 * (p n : ℝ)) - 1|} ⊆
        {G : SimpleGraph (Fin n) |
          ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 + ε / 2) <
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ)} ∪
        {G : SimpleGraph (Fin n) |
          (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
            ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG
      rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      rcases le_abs.mp hG with hpos | hneg
      · left
        have hmul : (1 + ε) * ((n : ℝ) ^ 2 * (p n : ℝ)) ≤
            2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) := by
          have := (le_div_iff₀ hn2p_pos).mp (by linarith : 1 + ε ≤
            2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) / ((n : ℝ) ^ 2 * (p n : ℝ)))
          linarith
        nlinarith
      · right
        have hmul : 2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) ≤
            (1 - ε) * ((n : ℝ) ^ 2 * (p n : ℝ)) := by
          have := (div_le_iff₀ hn2p_pos).mp (by linarith :
            2 * ((n : ℝ) - ((G \ H n).dominationNumber : ℝ)) / ((n : ℝ) ^ 2 * (p n : ℝ)) ≤
              1 - ε)
          linarith
        nlinarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hsum_zero :
      Filter.Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 + ε / 2) <
            (n : ℝ) - ((G \ H n).dominationNumber : ℝ)} +
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          (n : ℝ) - ((G \ H n).dominationNumber : ℝ) <
            ((n : ℝ) ^ 2 * (p n : ℝ) / 2) * (1 - ε / 2)})
        Filter.atTop (nhds 0) := by
    simpa using hupper_zero.add hlower_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) htotal_ev

end Theorem2a

end Papers.arxiv_2301_05386
