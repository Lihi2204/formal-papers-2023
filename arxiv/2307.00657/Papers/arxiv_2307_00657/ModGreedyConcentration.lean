module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_00657.Algorithm
public import Papers.arxiv_2307_00657.ModifiedGreedyODE

import PaperLib.Probability.Combinatorics.DifferentialEquationMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic
import Papers.arxiv_2307_00657.CombinatorialBounds
import Papers.arxiv_2307_00657.DeferredDecisions

/-!
# Concentration for the MODIFIED GREEDY Rainbow Matching Algorithm

This module applies Warnke's differential equation method
(`ProbabilityTheory.warnke_differential_equation_method`) to the **MODIFIED GREEDY** rainbow
matching algorithm on `SimpleGraph.uniformRandom (Fin n) (mOf c n)` with `qOf κ n` uniform random
colors, formalizing the Section 3 concentration analysis of Bennett, Cooper, and Frieze,
*Rainbow Greedy Matching Algorithms* (`arXiv:2307.00657`, `main.tex:283-288, 672-687`).

## Main results

- `modGreedy_trajectory_whp`: simultaneous trajectory concentration (`\eqref{sol2}`,
  `main.tex:679-683`) of `vertCount` and `edgeCount` around `n · modGreedyN c κ (t / n)` and
  `n · modGreedyM c κ (t / n)` uniformly on `t ≤ ⌊σ * n⌋₊` for every `0 < σ < modGreedyTau0 c κ`.
- `modGreedy_finalMatchingSize_whp`: additive concentration of the final rainbow matching size
  `finalMatchingSize ω / n → 1 - modGreedyTau0 c κ` in probability (`\eqref{mumu}`,
  `main.tex:283-288, 683-687`).
- `modGreedy_finalMatchingSize_ratio_whp`: multiplicative concentration
  `finalMatchingSize ω / ((1 - modGreedyTau0 c κ) * n) → 1` in probability.
-/

public section

namespace Papers.arxiv_2307_00657

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset MeasureTheory ProbabilityTheory Topology

/-! ### 1. Elementary Helpers, Fixed Open Domain, and Vector Field Regularity -/

private def modGreedyDomain (κ σ N_min M_min M_max Q_min : ℝ) : Set (ℝ × (Fin 2 → ℝ)) :=
  {z | -1 / 4 < z.1 ∧ z.1 < (σ + 1) / 2 ∧
       N_min < z.2 0 ∧ z.2 0 < 2 ∧
       M_min < z.2 1 ∧ z.2 1 < M_max ∧
       Q_min < z.2 0 + z.1 + κ - 1}

private noncomputable def modGreedyVecField (κ : ℝ) (z : ℝ × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  modGreedySystemF κ z.1 (z.2 0) (z.2 1)

private lemma choose_two_cast {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hmul : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hR := congrArg (fun t : ℕ ↦ (t : ℝ)) hmul
  push_cast [Nat.cast_sub hk] at hR; linarith

private lemma valid_params_of_large {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {n : ℕ}
    (hn1 : 1 ≤ n) (hnc : c + 1 ≤ n) (hnκ : 1 / κ ≤ n) :
    mOf c n ≤ n.choose 2 ∧ 0 < qOf κ n := by
  refine ⟨?_, ?_⟩
  · have h1 : (mOf c n : ℝ) ≤ c * n / 2 := by rw [mOf_def]; exact Nat.floor_le (by positivity)
    have h2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := choose_two_cast hn1
    have h3 : c * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : c ≤ (n : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n) |>.trans_eq (mul_comm _ _)
    exact_mod_cast (show (mOf c n : ℝ) ≤ (n.choose 2 : ℝ) by rw [h2]; linarith)
  · rw [qOf_def]
    exact Nat.floor_pos.mpr ((div_le_iff₀ hκ).mp hnκ |> fun h ↦ by linarith)

private lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]; exact this hv hu (le_of_not_ge huv)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
    abs_of_nonpos (sub_nonpos.mpr huv)]
  have h1 : 1 + (u - v) ≤ Real.exp (u - v) := by simpa [add_comm] using Real.add_one_le_exp (u - v)
  have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have h3 : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (u - v)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h4 : 0 ≤ 1 - Real.exp (u - v) := by
    linarith [Real.exp_le_one_iff.mpr (by linarith : u - v ≤ 0)]
  rw [h3]
  calc Real.exp (-u) * (1 - Real.exp (u - v)) ≤ 1 * (v - u) :=
        mul_le_mul h2 (by linarith) h4 zero_le_one
    _ = -(u - v) := by ring

private lemma continuousOn_modGreedyN_tau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ContinuousOn (modGreedyN c κ) (Icc 0 (modGreedyTau0 c κ)) :=
  fun _ hτ ↦ (hasDerivWithinAt_modGreedyN hc hκ hτ).continuousWithinAt

private lemma continuousOn_modGreedyQ_tau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ContinuousOn (modGreedyQ c κ) (Icc 0 (modGreedyTau0 c κ)) := by
  have hfun : modGreedyQ c κ = fun τ ↦ modGreedyN c κ τ + τ + κ - 1 := funext (modGreedyQ_def c κ)
  rw [hfun]
  exact (((continuousOn_modGreedyN_tau0 hc hκ).add continuousOn_id).add continuousOn_const).sub
    continuousOn_const

private lemma continuousOn_modGreedyM_tau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ContinuousOn (modGreedyM c κ) (Icc 0 (modGreedyTau0 c κ)) := by
  have hfun : modGreedyM c κ = fun τ ↦ (c / (2 * κ)) * (modGreedyN c κ τ) ^ 2 * modGreedyQ c κ τ :=
    funext (modGreedyM_def c κ)
  rw [hfun]
  exact (continuousOn_const.mul ((continuousOn_modGreedyN_tau0 hc hκ).pow 2)).mul
    (continuousOn_modGreedyQ_tau0 hc hκ)

private lemma exists_domain_params {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ : σ < modGreedyTau0 c κ) :
    ∃ N_min M_min M_max Q_min : ℝ,
      0 < N_min ∧ 0 < M_min ∧ 0 < Q_min ∧ M_min < M_max ∧
      (∀ τ ∈ Icc 0 σ, 2 * N_min ≤ modGreedyN c κ τ ∧ modGreedyN c κ τ ≤ 1) ∧
      (∀ τ ∈ Icc 0 σ, 2 * Q_min ≤ modGreedyQ c κ τ) ∧
      (∀ τ ∈ Icc 0 σ, 2 * M_min ≤ modGreedyM c κ τ ∧ modGreedyM c κ τ + 1 ≤ M_max) := by
  have hsub : Icc 0 σ ⊆ Icc 0 (modGreedyTau0 c κ) := Icc_subset_Icc_right hσ.le
  have hne : (Icc (0 : ℝ) σ).Nonempty := ⟨0, left_mem_Icc.mpr hσ0.le⟩
  obtain ⟨τN, hτN_mem, hτN_min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((continuousOn_modGreedyN_tau0 hc hκ).mono hsub)
  obtain ⟨τQ, hτQ_mem, hτQ_min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((continuousOn_modGreedyQ_tau0 hc hκ).mono hsub)
  obtain ⟨τM₁, hτM₁_mem, hτM₁_min⟩ :=
    isCompact_Icc.exists_isMinOn hne ((continuousOn_modGreedyM_tau0 hc hκ).mono hsub)
  obtain ⟨τM₂, hτM₂_mem, hτM₂_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne ((continuousOn_modGreedyM_tau0 hc hκ).mono hsub)
  have hN_pos : 0 < modGreedyN c κ τN :=
    modGreedyN_pos_of_lt_tau0 hc hκ hτN_mem.1 (lt_of_le_of_lt hτN_mem.2 hσ)
  have hQ_pos : 0 < modGreedyQ c κ τQ :=
    modGreedyQ_pos hc hκ hτQ_mem.1 (hτQ_mem.2.trans hσ.le)
  have hM_pos : 0 < modGreedyM c κ τM₁ := by
    rw [modGreedyM_def]
    have h1 := modGreedyN_pos_of_lt_tau0 hc hκ hτM₁_mem.1 (lt_of_le_of_lt hτM₁_mem.2 hσ)
    have h2 := modGreedyQ_pos hc hκ hτM₁_mem.1 (hτM₁_mem.2.trans hσ.le)
    positivity
  refine ⟨modGreedyN c κ τN / 2, modGreedyM c κ τM₁ / 2, modGreedyM c κ τM₂ + 1,
    modGreedyQ c κ τQ / 2, half_pos hN_pos, half_pos hM_pos, half_pos hQ_pos, ?_, ?_, ?_, ?_⟩
  · have hle : modGreedyM c κ τM₁ ≤ modGreedyM c κ τM₂ := hτM₁_min hτM₂_mem
    linarith
  · intro τ hτ
    have hle : modGreedyN c κ τN ≤ modGreedyN c κ τ := hτN_min hτ
    exact ⟨by linarith, modGreedyN_le_one hc hκ hτ.1 (hτ.2.trans hσ.le)⟩
  · intro τ hτ
    have hle : modGreedyQ c κ τQ ≤ modGreedyQ c κ τ := hτQ_min hτ
    linarith
  · intro τ hτ
    have hle1 : modGreedyM c κ τM₁ ≤ modGreedyM c κ τ := hτM₁_min hτ
    have hle2 : modGreedyM c κ τ ≤ modGreedyM c κ τM₂ := hτM₂_max hτ
    exact ⟨by linarith, by linarith⟩

private lemma modGreedyVecField_bound_and_lip {κ σ N_min M_min M_max Q_min : ℝ}
    (hN : 0 < N_min) (hM : 0 < M_min) (hQ : 0 < Q_min) (hMM : M_min < M_max) :
    ∃ L R : ℝ, 0 < L ∧ 1 ≤ R ∧
      (∀ z ∈ modGreedyDomain κ σ N_min M_min M_max Q_min,
        ∀ k, |modGreedyVecField κ z k| ≤ R) ∧
      (∀ k, LipschitzOnWith (Real.toNNReal L)
        (fun z ↦ modGreedyVecField κ z k) (modGreedyDomain κ σ N_min M_min M_max Q_min)) := by
  have hMmax : 0 < M_max := hM.trans hMM
  let L_lam : ℝ := 2 * (2 + M_max) / N_min ^ 2
  let L : ℝ := max 1 (L_lam + (2 + 2 * M_max / N_min) * L_lam + 1 / Q_min +
    M_max * L_lam / Q_min + 2 * M_max / Q_min ^ 2)
  let R : ℝ := max 2 (4 * M_max / N_min + M_max / Q_min)
  have hL_lam : 0 ≤ L_lam := by positivity
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge : 1 ≤ R := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨L, R, hL_pos, hR_ge, ?_, ?_⟩
  · intro z hz k
    rcases hz with ⟨_, _, hN1, _, hM1, hM2, hQ1⟩
    have hNz : 0 < z.2 0 := hN.trans hN1
    have hMz : 0 < z.2 1 := hM.trans hM1
    have hQz : 0 < z.2 0 + z.1 + κ - 1 := hQ.trans hQ1
    set lam := 2 * z.2 1 / z.2 0
    have hlam_nn : 0 ≤ lam := by positivity
    have hlam_le : lam ≤ 2 * M_max / N_min :=
      div_le_div₀ (by positivity) (by linarith) hN hN1.le
    have he_pos : 0 < Real.exp (-lam) := Real.exp_pos _
    have he_le1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    fin_cases k
    · simp only [Fin.zero_eta, modGreedyVecField, modGreedySystemF_zero]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |Real.exp (-lam) - 2| ≤ 2).trans
        (le_max_left _ _)
    · simp only [Fin.mk_one, modGreedyVecField, modGreedySystemF_one]
      have h1 : |lam * (Real.exp (-lam) - 2)| ≤ 4 * M_max / N_min := by
        rw [abs_mul, abs_of_nonneg hlam_nn]
        calc lam * |Real.exp (-lam) - 2| ≤ (2 * M_max / N_min) * 2 :=
              mul_le_mul hlam_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                (abs_nonneg _) (by positivity)
          _ = 4 * M_max / N_min := by ring
      have h2 : |z.2 1 * (1 - Real.exp (-lam)) / (z.2 0 + z.1 + κ - 1)| ≤ M_max / Q_min := by
        have h1e : |1 - Real.exp (-lam)| = 1 - Real.exp (-lam) := abs_of_nonneg (by linarith)
        rw [abs_div, abs_mul, abs_of_pos hMz, h1e, abs_of_pos hQz]
        have hnum : z.2 1 * (1 - Real.exp (-lam)) ≤ M_max := by
          calc z.2 1 * (1 - Real.exp (-lam)) ≤ M_max * 1 :=
                mul_le_mul hM2.le (by linarith) (by linarith) hMmax.le
            _ = M_max := mul_one _
        exact div_le_div₀ hMmax.le hnum hQ hQ1.le
      exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (le_max_right _ _)
  · intro k
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    rw [Real.coe_toNNReal L hL_pos.le, Real.dist_eq]
    rcases hz₁ with ⟨_, _, hN₁, hN₁u, hM₁, hM₁u, hQ₁⟩
    rcases hz₂ with ⟨_, _, hN₂, hN₂u, hM₂, hM₂u, hQ₂⟩
    set d := dist z₁ z₂
    have hd_nn : 0 ≤ d := dist_nonneg
    have hdt : |z₁.1 - z₂.1| ≤ d := by simp [d, Real.dist_eq, Prod.dist_eq]
    have hdN : |z₁.2 0 - z₂.2 0| ≤ d := calc
      |z₁.2 0 - z₂.2 0| = dist (z₁.2 0) (z₂.2 0) := (Real.dist_eq _ _).symm
      _ ≤ dist z₁.2 z₂.2 := dist_le_pi_dist z₁.2 z₂.2 0
      _ ≤ d := by simp [d, Prod.dist_eq]
    have hdM : |z₁.2 1 - z₂.2 1| ≤ d := calc
      |z₁.2 1 - z₂.2 1| = dist (z₁.2 1) (z₂.2 1) := (Real.dist_eq _ _).symm
      _ ≤ dist z₁.2 z₂.2 := dist_le_pi_dist z₁.2 z₂.2 1
      _ ≤ d := by simp [d, Prod.dist_eq]
    set Q₁ := z₁.2 0 + z₁.1 + κ - 1; set Q₂ := z₂.2 0 + z₂.1 + κ - 1
    have hQ₁_pos : 0 < Q₁ := hQ.trans hQ₁
    have hQ₂_pos : 0 < Q₂ := hQ.trans hQ₂
    have hdQ : |Q₁ - Q₂| ≤ 2 * d := by
      rw [show Q₁ - Q₂ = (z₁.2 0 - z₂.2 0) + (z₁.1 - z₂.1) by dsimp only [Q₁, Q₂]; ring]
      linarith [abs_add_le (z₁.2 0 - z₂.2 0) (z₁.1 - z₂.1)]
    have hN₁_pos : 0 < z₁.2 0 := hN.trans hN₁
    have hN₂_pos : 0 < z₂.2 0 := hN.trans hN₂
    have hM₂_pos : 0 < z₂.2 1 := hM.trans hM₂
    set lam₁ := 2 * z₁.2 1 / z₁.2 0; set lam₂ := 2 * z₂.2 1 / z₂.2 0
    have hlam₁_nn : 0 ≤ lam₁ := div_nonneg (by linarith [hM.trans hM₁]) hN₁_pos.le
    have hlam₂_nn : 0 ≤ lam₂ := div_nonneg (by linarith) hN₂_pos.le
    have hlam₂_le : lam₂ ≤ 2 * M_max / N_min := div_le_div₀ (by positivity) (by linarith) hN hN₂.le
    have hdlam : |lam₁ - lam₂| ≤ L_lam * d := by
      have heq : lam₁ - lam₂ =
          2 * ((z₁.2 1 - z₂.2 1) * z₂.2 0 + z₂.2 1 * (z₂.2 0 - z₁.2 0)) / (z₁.2 0 * z₂.2 0) := by
        dsimp only [lam₁, lam₂]; field_simp [hN₁_pos.ne', hN₂_pos.ne']; ring
      rw [heq, abs_div, abs_of_pos (mul_pos hN₁_pos hN₂_pos)]
      have hnum : |2 * ((z₁.2 1 - z₂.2 1) * z₂.2 0 + z₂.2 1 * (z₂.2 0 - z₁.2 0))| ≤
          2 * (2 + M_max) * d := by
        rw [abs_mul, abs_of_pos two_pos]
        have htri := abs_add_le ((z₁.2 1 - z₂.2 1) * z₂.2 0) (z₂.2 1 * (z₂.2 0 - z₁.2 0))
        rw [abs_mul, abs_mul, abs_of_pos hN₂_pos, abs_of_pos hM₂_pos, abs_sub_comm (z₂.2 0)] at htri
        have ha : |z₁.2 1 - z₂.2 1| * z₂.2 0 ≤ d * 2 :=
          mul_le_mul hdM hN₂u.le hN₂_pos.le hd_nn
        have hb : z₂.2 1 * |z₁.2 0 - z₂.2 0| ≤ M_max * d :=
          mul_le_mul hM₂u.le hdN (abs_nonneg _) hMmax.le
        linarith
      have hden : N_min ^ 2 ≤ z₁.2 0 * z₂.2 0 := by
        rw [sq]; exact mul_le_mul hN₁.le hN₂.le hN.le hN₁_pos.le
      calc |2 * ((z₁.2 1 - z₂.2 1) * z₂.2 0 + z₂.2 1 * (z₂.2 0 - z₁.2 0))| / (z₁.2 0 * z₂.2 0)
          ≤ (2 * (2 + M_max) * d) / N_min ^ 2 :=
            div_le_div₀ (by positivity) hnum (pow_pos hN 2) hden
        _ = L_lam * d := by dsimp only [L_lam]; ring
    set e₁ := Real.exp (-lam₁); set e₂ := Real.exp (-lam₂)
    have hde : |e₁ - e₂| ≤ L_lam * d := (abs_exp_neg_sub_le hlam₁_nn hlam₂_nn).trans hdlam
    have he₁_pos : 0 < e₁ := Real.exp_pos _
    have he₁_le1 : e₁ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he₂_pos : 0 < e₂ := Real.exp_pos _
    have he₂_le1 : e₂ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    fin_cases k
    · simp only [Fin.zero_eta, modGreedyVecField, modGreedySystemF_zero]
      rw [show e₁ - 2 - (e₂ - 2) = e₁ - e₂ by ring]
      have hL1 : L_lam ≤ L := le_trans (by
        have : 0 ≤ (2 + 2 * M_max / N_min) * L_lam + 1 / Q_min +
            M_max * L_lam / Q_min + 2 * M_max / Q_min ^ 2 := by positivity
        linarith) (le_max_right _ _)
      exact hde.trans (mul_le_mul_of_nonneg_right hL1 hd_nn)
    · simp only [Fin.mk_one, modGreedyVecField, modGreedySystemF_one]
      have hpart1 : |lam₁ * (e₁ - 2) - lam₂ * (e₂ - 2)| ≤
          (2 + 2 * M_max / N_min) * L_lam * d := by
        rw [show lam₁ * (e₁ - 2) - lam₂ * (e₂ - 2) =
          (lam₁ - lam₂) * (e₁ - 2) + lam₂ * (e₁ - e₂) by ring]
        have htri := abs_add_le ((lam₁ - lam₂) * (e₁ - 2)) (lam₂ * (e₁ - e₂))
        rw [abs_mul, abs_mul, abs_of_nonneg hlam₂_nn] at htri
        have ha : |lam₁ - lam₂| * |e₁ - 2| ≤ (L_lam * d) * 2 :=
          mul_le_mul hdlam (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
        have hb : lam₂ * |e₁ - e₂| ≤ (2 * M_max / N_min) * (L_lam * d) :=
          mul_le_mul hlam₂_le hde (abs_nonneg _) (by positivity)
        linarith
      have hpart2 : |z₁.2 1 * (1 - e₁) / Q₁ - z₂.2 1 * (1 - e₂) / Q₂| ≤
          (1 / Q_min + M_max * L_lam / Q_min + 2 * M_max / Q_min ^ 2) * d := by
        have heq : z₁.2 1 * (1 - e₁) / Q₁ - z₂.2 1 * (1 - e₂) / Q₂ =
            (z₁.2 1 - z₂.2 1) * (1 - e₁) / Q₁ + z₂.2 1 * (e₂ - e₁) / Q₁ +
              z₂.2 1 * (1 - e₂) * (Q₂ - Q₁) / (Q₁ * Q₂) := by
          field_simp [hQ₁_pos.ne', hQ₂_pos.ne']; ring
        rw [heq]
        have ht1 : |(z₁.2 1 - z₂.2 1) * (1 - e₁) / Q₁| ≤ (1 / Q_min) * d := by
          have h1e : |1 - e₁| = 1 - e₁ := abs_of_nonneg (by linarith)
          rw [abs_div, abs_mul, h1e, abs_of_pos hQ₁_pos]
          have hnum : |z₁.2 1 - z₂.2 1| * (1 - e₁) ≤ d := by
            calc |z₁.2 1 - z₂.2 1| * (1 - e₁) ≤ d * 1 :=
                  mul_le_mul hdM (by linarith) (by linarith) hd_nn
              _ = d := mul_one _
          calc |z₁.2 1 - z₂.2 1| * (1 - e₁) / Q₁ ≤ d / Q_min :=
                div_le_div₀ hd_nn hnum hQ hQ₁.le
            _ = (1 / Q_min) * d := by ring
        have ht2 : |z₂.2 1 * (e₂ - e₁) / Q₁| ≤ (M_max * L_lam / Q_min) * d := by
          rw [abs_div, abs_mul, abs_of_pos hM₂_pos, abs_sub_comm e₂ e₁, abs_of_pos hQ₁_pos]
          have hnum : z₂.2 1 * |e₁ - e₂| ≤ M_max * (L_lam * d) :=
            mul_le_mul hM₂u.le hde (abs_nonneg _) hMmax.le
          calc z₂.2 1 * |e₁ - e₂| / Q₁ ≤ M_max * (L_lam * d) / Q_min :=
                div_le_div₀ (by positivity) hnum hQ hQ₁.le
            _ = (M_max * L_lam / Q_min) * d := by ring
        have ht3 : |z₂.2 1 * (1 - e₂) * (Q₂ - Q₁) / (Q₁ * Q₂)| ≤
            (2 * M_max / Q_min ^ 2) * d := by
          have h1e : |1 - e₂| = 1 - e₂ := abs_of_nonneg (by linarith)
          rw [abs_div, abs_mul, abs_mul, abs_of_pos hM₂_pos, h1e, abs_sub_comm Q₂ Q₁,
            abs_of_pos (mul_pos hQ₁_pos hQ₂_pos)]
          have h1 : z₂.2 1 * (1 - e₂) ≤ M_max := by
            calc z₂.2 1 * (1 - e₂) ≤ M_max * 1 :=
                  mul_le_mul hM₂u.le (by linarith) (by linarith) hMmax.le
              _ = M_max := mul_one _
          have hnum : z₂.2 1 * (1 - e₂) * |Q₁ - Q₂| ≤ M_max * (2 * d) :=
            mul_le_mul h1 hdQ (abs_nonneg _) hMmax.le
          have hden : Q_min ^ 2 ≤ Q₁ * Q₂ := by
            rw [sq]; exact mul_le_mul hQ₁.le hQ₂.le hQ.le hQ₁_pos.le
          calc z₂.2 1 * (1 - e₂) * |Q₁ - Q₂| / (Q₁ * Q₂) ≤ M_max * (2 * d) / Q_min ^ 2 :=
                div_le_div₀ (by positivity) hnum (pow_pos hQ 2) hden
            _ = (2 * M_max / Q_min ^ 2) * d := by ring
        have htri1 := abs_add_le
          ((z₁.2 1 - z₂.2 1) * (1 - e₁) / Q₁ + z₂.2 1 * (e₂ - e₁) / Q₁)
          (z₂.2 1 * (1 - e₂) * (Q₂ - Q₁) / (Q₁ * Q₂))
        have htri2 := abs_add_le
          ((z₁.2 1 - z₂.2 1) * (1 - e₁) / Q₁) (z₂.2 1 * (e₂ - e₁) / Q₁)
        linarith
      have htri : |(lam₁ * (e₁ - 2) - z₁.2 1 * (1 - e₁) / Q₁) -
          (lam₂ * (e₂ - 2) - z₂.2 1 * (1 - e₂) / Q₂)| ≤
          |lam₁ * (e₁ - 2) - lam₂ * (e₂ - 2)| +
            |z₁.2 1 * (1 - e₁) / Q₁ - z₂.2 1 * (1 - e₂) / Q₂| := by
        rw [show (lam₁ * (e₁ - 2) - z₁.2 1 * (1 - e₁) / Q₁) -
            (lam₂ * (e₂ - 2) - z₂.2 1 * (1 - e₂) / Q₂) =
            (lam₁ * (e₁ - 2) - lam₂ * (e₂ - 2)) -
              (z₁.2 1 * (1 - e₁) / Q₁ - z₂.2 1 * (1 - e₂) / Q₂) by ring]
        exact abs_sub _ _
      have hL2 : (2 + 2 * M_max / N_min) * L_lam + 1 / Q_min +
          M_max * L_lam / Q_min + 2 * M_max / Q_min ^ 2 ≤ L :=
        le_trans (by linarith) (le_max_right _ _)
      calc _ ≤ ((2 + 2 * M_max / N_min) * L_lam + 1 / Q_min +
              M_max * L_lam / Q_min + 2 * M_max / Q_min ^ 2) * d := by linarith
        _ ≤ L * d := mul_le_mul_of_nonneg_right hL2 hd_nn

/-! ### 2. Stepwise Support, Drift, and Tail Helpers -/

private lemma modGreedy_step_abs_bounds {n m q t : ℕ} {hm : m ≤ n.choose 2} {hq : 0 < q}
    {ω : AlgRun n q} (hω : ω ∈ (modGreedyRunPMF n m q hm hq).support) (ht : t < n) :
    |(vertCount ω (t + 1) : ℝ) - (vertCount ω t : ℝ)| ≤ 2 ∧
      |(edgeCount ω (t + 1) : ℝ) - (edgeCount ω t : ℝ)| ≤ (m : ℝ) := by
  have ⟨hcard, _, hstep⟩ := modGreedy_support_props hω
  have hvalid := modGreedy_validState hω t
  have hE_le_m : edgeCount ω t ≤ m := by
    rw [edgeCount_eq, ← hcard]
    have hsub : ((runState ω t).edges : Set (Sym2 (Fin n))) ⊆ ω.1.edgeSet :=
      fun e he ↦ hvalid.edges_subset e he
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
  rcases mem_support_modGreedyStepPMF hvalid (hstep t ht) with
    ⟨_, heq⟩ | ⟨e, _, heq⟩ | ⟨v, hv, _, heq⟩
  · simp [vertCount_eq, edgeCount_eq, heq]
  · refine ⟨?_, ?_⟩
    · have hle : vertCount ω (t + 1) ≤ vertCount ω t := by
        rw [vertCount_eq, vertCount_eq, heq, removeEdgeAndColor_verts]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hge : vertCount ω t ≤ vertCount ω (t + 1) + 2 := by
        have hcov : (runState ω t).verts ⊆ (runState ω (t + 1)).verts ∪ e.toFinset := by
          intro w hw
          rw [Finset.mem_union, heq, removeEdgeAndColor_verts, Finset.mem_filter, Sym2.mem_toFinset]
          by_cases hwe : w ∈ e
          · exact Or.inr hwe
          · exact Or.inl ⟨hw, hwe⟩
        have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have h2 : e.toFinset.card ≤ 2 := by
          induction e using Sym2.ind with | _ a b =>
          rw [Sym2.toFinset_mk_eq]
          exact (Finset.card_insert_le _ _).trans (by simp)
        simp only [vertCount_eq]; omega
      have hleR : (vertCount ω (t + 1) : ℝ) ≤ (vertCount ω t : ℝ) := by exact_mod_cast hle
      have hgeR : (vertCount ω t : ℝ) ≤ (vertCount ω (t + 1) : ℝ) + 2 := by exact_mod_cast hge
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hle : edgeCount ω (t + 1) ≤ edgeCount ω t := by
        rw [edgeCount_eq, edgeCount_eq, heq, removeEdgeAndColor_edges]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have hleR : (edgeCount ω (t + 1) : ℝ) ≤ (edgeCount ω t : ℝ) := by exact_mod_cast hle
      have hmR : (edgeCount ω t : ℝ) ≤ (m : ℝ) := by exact_mod_cast hE_le_m
      rw [abs_of_nonpos (by linarith)]
      linarith [Nat.cast_nonneg (α := ℝ) (edgeCount ω (t + 1))]
  · have hvc : vertCount ω (t + 1) + 1 = vertCount ω t := by
      rw [vertCount_eq, vertCount_eq, heq, removeIsolatedVertex_verts]
      exact Finset.card_erase_add_one hv
    have hec : edgeCount ω (t + 1) = edgeCount ω t := by
      rw [edgeCount_eq, edgeCount_eq, heq, removeIsolatedVertex_edges]
    refine ⟨?_, by rw [hec, sub_self, abs_zero]; positivity⟩
    have hvcR : (vertCount ω (t + 1) : ℝ) + 1 = (vertCount ω t : ℝ) := by exact_mod_cast hvc
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isoProb_mem_Icc (ν m : ℕ) : 0 ≤ isoProb ν m ∧ isoProb ν m ≤ 1 := by
  rw [isoProb_def]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : ((ν.choose 2).choose m : ℝ) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h0))]
    exact_mod_cast Nat.choose_le_choose m (Nat.choose_le_choose 2 (Nat.sub_le ν 1))

private lemma modGreedy_drift_error {N_min M_max Q_min : ℝ} (hN : 0 < N_min) (hM : 0 < M_max)
    (hQ : 0 < Q_min) {n ν m q_t : ℕ} {Q : ℝ} (hn : 0 < n) (hν8 : 8 ≤ ν)
    (h4m : 4 * m ≤ ν * (ν - 1)) (hq1 : 1 ≤ q_t)
    (hν_ge : N_min * n ≤ ν) (hν1_ge : (N_min / 2) * n ≤ (ν : ℝ) - 1)
    (hm_le : (m : ℝ) ≤ M_max * n) (hQ_ge : Q_min ≤ Q) (hqt_ge : (Q_min / 2) * n ≤ q_t)
    (hQ_diff : |(q_t : ℝ) / n - Q| ≤ 1 / n) :
    let p₀ := isoProb ν m
    let lam := 2 * (m : ℝ) / (ν : ℝ)
    let C₀ := 32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3
    let C₁ := (2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2 +
      16 * M_max / (N_min * Q_min) + M_max * C₀ / Q_min + 2 * M_max / Q_min ^ 2
    |p₀ - Real.exp (-lam)| ≤ C₀ / n ∧
      |-(lam + (2 * (m : ℝ) / ((ν : ℝ) - 1)) * (1 - p₀) - 2 * lam / ((ν : ℝ) - 1)) *
            (1 - 1 / (q_t : ℝ)) - ((m : ℝ) / (q_t : ℝ)) * (1 - p₀) -
          (lam * (Real.exp (-lam) - 2) - ((m : ℝ) / n) * (1 - Real.exp (-lam)) / Q)| ≤
        C₁ / n := by
  dsimp only
  set p₀ := isoProb ν m; set lam := 2 * (m : ℝ) / (ν : ℝ); set e := Real.exp (-lam)
  set C₀ := 32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hν_pos : (0 : ℝ) < ν := by positivity
  have hν8R : (8 : ℝ) ≤ ν := by exact_mod_cast hν8
  have hν1_pos : (0 : ℝ) < (ν : ℝ) - 1 := by linarith
  have hqt_pos : (0 : ℝ) < q_t := by exact_mod_cast (by omega : 0 < q_t)
  have hQ_pos : 0 < Q := lt_of_lt_of_le hQ hQ_ge
  have hp₀_bounds := isoProb_mem_Icc ν m
  have hp₀_err : |p₀ - e| ≤ C₀ / n := by
    have hsq : (N_min * n) ^ 2 ≤ (ν : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hν_ge 2
    have h1 : 32 * (m : ℝ) / (ν : ℝ) ^ 2 ≤ (32 * M_max / N_min ^ 2) / n := by
      calc 32 * (m : ℝ) / (ν : ℝ) ^ 2 ≤ 32 * (M_max * n) / (N_min * n) ^ 2 :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hsq
        _ = (32 * M_max / N_min ^ 2) / n := by field_simp [hN.ne', hn_pos.ne']
    have h2 : 4 * (m : ℝ) ^ 2 / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) ≤
        (8 * M_max ^ 2 / N_min ^ 3) / n := by
      have hnum : 4 * (m : ℝ) ^ 2 ≤ 4 * (M_max * n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 2) (by norm_num)
      have hden : (N_min * n) ^ 2 * ((N_min / 2) * n) ≤ (ν : ℝ) ^ 2 * ((ν : ℝ) - 1) :=
        mul_le_mul hsq hν1_ge (by positivity) (by positivity)
      calc 4 * (m : ℝ) ^ 2 / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1))
          ≤ 4 * (M_max * n) ^ 2 / ((N_min * n) ^ 2 * ((N_min / 2) * n)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (8 * M_max ^ 2 / N_min ^ 3) / n := by field_simp [hN.ne', hn_pos.ne']; ring
    calc |p₀ - e| ≤ 32 * (m : ℝ) / (ν : ℝ) ^ 2 + 4 * (m : ℝ) ^ 2 / ((ν : ℝ) ^ 2 * ((ν : ℝ) - 1)) :=
          abs_isoProb_sub_exp_le hν8 h4m
      _ ≤ (32 * M_max / N_min ^ 2) / n + (8 * M_max ^ 2 / N_min ^ 3) / n := add_le_add h1 h2
      _ = C₀ / n := by dsimp only [C₀]; ring
  refine ⟨hp₀_err, ?_⟩
  have hlam_nn : 0 ≤ lam := by positivity
  have hlam_le : lam ≤ 2 * M_max / N_min := by
    calc lam ≤ 2 * (M_max * n) / (N_min * n) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hν_ge
      _ = 2 * M_max / N_min := by field_simp [hn_pos.ne']
  set A := lam + (2 * (m : ℝ) / ((ν : ℝ) - 1)) * (1 - p₀) - 2 * lam / ((ν : ℝ) - 1)
  set M := (m : ℝ) / n; set Q_t := (q_t : ℝ) / n
  have hM_le : M ≤ M_max := (div_le_iff₀ hn_pos).mpr hm_le
  have hM_nn : 0 ≤ M := by positivity
  have hQt_ge : Q_min / 2 ≤ Q_t := (le_div_iff₀ hn_pos).mpr hqt_ge
  have hQt_pos : 0 < Q_t := lt_of_lt_of_le (half_pos hQ) hQt_ge
  have hsplit : -A * (1 - 1 / (q_t : ℝ)) - ((m : ℝ) / (q_t : ℝ)) * (1 - p₀) -
      (lam * (e - 2) - M * (1 - e) / Q) =
      (lam * (p₀ - e) + (-lam / ((ν : ℝ) - 1)) * (1 - p₀) + 2 * lam / ((ν : ℝ) - 1)) +
      A / (q_t : ℝ) +
      ((M / Q) * (p₀ - e) + M * (1 - p₀) * (Q_t - Q) / (Q * Q_t)) := by
    dsimp only [A, lam, M, Q_t]
    field_simp [hν_pos.ne', hν1_pos.ne', hqt_pos.ne', hQ_pos.ne', hn_pos.ne']; ring
  have hp1 : |lam * (p₀ - e) + (-lam / ((ν : ℝ) - 1)) * (1 - p₀) + 2 * lam / ((ν : ℝ) - 1)| ≤
      ((2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2) / n := by
    have h1 : |lam * (p₀ - e)| ≤ ((2 * M_max / N_min) * C₀) / n := by
      rw [abs_mul, abs_of_nonneg hlam_nn]
      calc lam * |p₀ - e| ≤ (2 * M_max / N_min) * (C₀ / n) :=
            mul_le_mul hlam_le hp₀_err (abs_nonneg _) (by positivity)
        _ = ((2 * M_max / N_min) * C₀) / n := by ring
    have h2 : |(-lam / ((ν : ℝ) - 1)) * (1 - p₀)| ≤ (4 * M_max / N_min ^ 2) / n := by
      have h1p : |1 - p₀| = 1 - p₀ := abs_of_nonneg (by linarith [hp₀_bounds.2])
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hlam_nn, abs_of_pos hν1_pos, h1p]
      calc lam / ((ν : ℝ) - 1) * (1 - p₀) ≤ lam / ((ν : ℝ) - 1) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [hp₀_bounds.1]) (by positivity)
        _ ≤ (2 * M_max / N_min) / ((N_min / 2) * n) := by
            rw [mul_one]; exact div_le_div₀ (by positivity) hlam_le (by positivity) hν1_ge
        _ = (4 * M_max / N_min ^ 2) / n := by field_simp [hN.ne', hn_pos.ne']; ring
    have h3 : |2 * lam / ((ν : ℝ) - 1)| ≤ (8 * M_max / N_min ^ 2) / n := by
      rw [abs_of_nonneg (by positivity)]
      calc 2 * lam / ((ν : ℝ) - 1) ≤ 2 * (2 * M_max / N_min) / ((N_min / 2) * n) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hν1_ge
        _ = (8 * M_max / N_min ^ 2) / n := by field_simp [hN.ne', hn_pos.ne']; ring
    have htri1 := abs_add_le
      (lam * (p₀ - e) + (-lam / ((ν : ℝ) - 1)) * (1 - p₀)) (2 * lam / ((ν : ℝ) - 1))
    have htri2 := abs_add_le (lam * (p₀ - e)) ((-lam / ((ν : ℝ) - 1)) * (1 - p₀))
    calc _ ≤ ((2 * M_max / N_min) * C₀) / n + (4 * M_max / N_min ^ 2) / n +
            (8 * M_max / N_min ^ 2) / n := by linarith
      _ = ((2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2) / n := by ring
  have hp2 : |A / (q_t : ℝ)| ≤ (16 * M_max / (N_min * Q_min)) / n := by
    have hA_abs : |A| ≤ 8 * M_max / N_min := by
      have h2m : 2 * (m : ℝ) / ((ν : ℝ) - 1) ≤ 2 * lam := by
        dsimp only [lam]; rw [div_le_iff₀ hν1_pos]
        have hfac : 1 ≤ 2 * ((ν : ℝ) - 1) / (ν : ℝ) := by rw [one_le_div hν_pos]; linarith
        calc 2 * (m : ℝ) = 2 * (m : ℝ) * 1 := (mul_one _).symm
          _ ≤ 2 * (m : ℝ) * (2 * ((ν : ℝ) - 1) / (ν : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = 2 * (2 * (m : ℝ) / (ν : ℝ)) * ((ν : ℝ) - 1) := by ring
      have h2lam : 2 * lam / ((ν : ℝ) - 1) ≤ lam := by
        rw [div_le_iff₀ hν1_pos]
        exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (ν : ℝ) - 1) hlam_nn |>.trans_eq
          (mul_comm _ _)
      have hterm_nn : 0 ≤ (2 * (m : ℝ) / ((ν : ℝ) - 1)) * (1 - p₀) :=
        mul_nonneg (by positivity) (by linarith [hp₀_bounds.2])
      have hterm_le : (2 * (m : ℝ) / ((ν : ℝ) - 1)) * (1 - p₀) ≤ 2 * lam := by
        calc (2 * (m : ℝ) / ((ν : ℝ) - 1)) * (1 - p₀) ≤ (2 * lam) * 1 :=
              mul_le_mul h2m (by linarith [hp₀_bounds.1])
                (by linarith [hp₀_bounds.2]) (by positivity)
          _ = 2 * lam := mul_one _
      have h2lam_nn : 0 ≤ 2 * lam / ((ν : ℝ) - 1) := by positivity
      have hMN_pos : 0 < M_max / N_min := div_pos hM hN
      have h8 : 3 * (2 * M_max / N_min) ≤ 8 * M_max / N_min := by
        have : 8 * M_max / N_min - 3 * (2 * M_max / N_min) = 2 * (M_max / N_min) := by ring
        linarith
      rw [abs_of_nonneg (by dsimp only [A]; linarith)]
      dsimp only [A]; linarith
    rw [abs_div, abs_of_pos hqt_pos]
    calc |A| / (q_t : ℝ) ≤ (8 * M_max / N_min) / ((Q_min / 2) * n) :=
          div_le_div₀ (by positivity) hA_abs (by positivity) hqt_ge
      _ = (16 * M_max / (N_min * Q_min)) / n := by field_simp [hN.ne', hQ.ne', hn_pos.ne']; ring
  have hp3 : |(M / Q) * (p₀ - e) + M * (1 - p₀) * (Q_t - Q) / (Q * Q_t)| ≤
      (M_max * C₀ / Q_min + 2 * M_max / Q_min ^ 2) / n := by
    have h1 : |(M / Q) * (p₀ - e)| ≤ (M_max * C₀ / Q_min) / n := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (M / Q) * |p₀ - e| ≤ (M_max / Q_min) * (C₀ / n) :=
            mul_le_mul (div_le_div₀ hM.le hM_le hQ hQ_ge) hp₀_err (abs_nonneg _) (by positivity)
        _ = (M_max * C₀ / Q_min) / n := by ring
    have h2 : |M * (1 - p₀) * (Q_t - Q) / (Q * Q_t)| ≤ (2 * M_max / Q_min ^ 2) / n := by
      have h1p : |1 - p₀| = 1 - p₀ := abs_of_nonneg (by linarith [hp₀_bounds.2])
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hM_nn, h1p, abs_of_pos (mul_pos hQ_pos hQt_pos)]
      have hM1 : M * (1 - p₀) ≤ M_max := by
        calc M * (1 - p₀) ≤ M_max * 1 :=
              mul_le_mul hM_le (by linarith [hp₀_bounds.1]) (by linarith [hp₀_bounds.2]) hM.le
          _ = M_max := mul_one _
      have hnum : M * (1 - p₀) * |Q_t - Q| ≤ M_max * (1 / n) :=
        mul_le_mul hM1 hQ_diff (abs_nonneg _) hM.le
      have hden : Q_min * (Q_min / 2) ≤ Q * Q_t :=
        mul_le_mul hQ_ge hQt_ge (half_pos hQ).le hQ_pos.le
      calc M * (1 - p₀) * |Q_t - Q| / (Q * Q_t) ≤ M_max * (1 / n) / (Q_min * (Q_min / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (2 * M_max / Q_min ^ 2) / n := by field_simp [hQ.ne', hn_pos.ne']
    have htri := abs_add_le ((M / Q) * (p₀ - e)) (M * (1 - p₀) * (Q_t - Q) / (Q * Q_t))
    calc _ ≤ (M_max * C₀ / Q_min) / n + (2 * M_max / Q_min ^ 2) / n := by linarith
      _ = (M_max * C₀ / Q_min + 2 * M_max / Q_min ^ 2) / n := by ring
  rw [hsplit]
  have htri1 := abs_add_le
    ((lam * (p₀ - e) + (-lam / ((ν : ℝ) - 1)) * (1 - p₀) + 2 * lam / ((ν : ℝ) - 1)) +
      A / (q_t : ℝ))
    ((M / Q) * (p₀ - e) + M * (1 - p₀) * (Q_t - Q) / (Q * Q_t))
  have htri2 := abs_add_le
    (lam * (p₀ - e) + (-lam / ((ν : ℝ) - 1)) * (1 - p₀) + 2 * lam / ((ν : ℝ) - 1)) (A / (q_t : ℝ))
  calc _ ≤ ((2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2) / n +
          (16 * M_max / (N_min * Q_min)) / n +
          (M_max * C₀ / Q_min + 2 * M_max / Q_min ^ 2) / n := by linarith
    _ = ((2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2 +
          16 * M_max / (N_min * Q_min) + M_max * C₀ / Q_min +
          2 * M_max / Q_min ^ 2) / n := by ring

private lemma modGreedy_tail_eval_le {n q : ℕ} {V : Finset (Fin n)} {C : Finset (Fin q)}
    {m k : ℕ} {φ N_min M_max Q_min : ℝ} (hn : 0 < n) (hN : 0 < N_min) (hM : 0 < M_max)
    (hQ : 0 < Q_min) (hV4 : 4 ≤ V.card) (hm2 : m ≤ V.card.choose 2) (hC : 1 ≤ C.card)
    (hk1 : 1 ≤ k) (hφ : (3 * k : ℝ) ≤ φ)
    (hν_ge : N_min * n ≤ V.card) (hν1_ge : (N_min / 2) * n ≤ (V.card : ℝ) - 1)
    (hν2_ge : (N_min / 2) * n ≤ (V.card : ℝ) - 2)
    (hm_le : (m : ℝ) ≤ M_max * n) (hqt_ge : (Q_min / 2) * n ≤ C.card)
    (hk_small : (k : ℝ) ≤ (N_min / 2) ^ 2 * (n : ℝ) ^ 2 / 4)
    (hk_large : 16 * M_max * Real.exp 1 / N_min ≤ k ∧
      4 * M_max * Real.exp 1 / Q_min ≤ k) :
    modGreedyStepAvg V C m (fun _ μ' ↦ if φ < |(μ' : ℝ) - (m : ℝ)| then (1 : ℝ) else 0) ≤
      3 * (1 / 2 : ℝ) ^ k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hV4R : (4 : ℝ) ≤ V.card := by exact_mod_cast hV4
  have hV_pos : (0 : ℝ) < V.card := by linarith
  have hV1_pos : (0 : ℝ) < (V.card : ℝ) - 1 := by linarith
  have hV2_pos : (0 : ℝ) < (V.card : ℝ) - 2 := by linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hC_pos : (0 : ℝ) < C.card := by positivity
  have hcho1 : (V.card.choose 2 : ℝ) = (V.card : ℝ) * ((V.card : ℝ) - 1) / 2 :=
    choose_two_cast (by omega)
  have hcho2 : (((V.card - 1).choose 2 : ℕ) : ℝ) =
      ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) / 2 := by
    rw [choose_two_cast (by omega), Nat.cast_sub (by omega : 1 ≤ V.card)]; push_cast; ring
  have hsq2 : (N_min / 2) ^ 2 * (n : ℝ) ^ 2 ≤ ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
    have : (N_min / 2 * n) * (N_min / 2 * n) ≤ ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) :=
      mul_le_mul hν1_ge hν2_ge (by positivity) hV1_pos.le
    linarith
  have hk2 : k < (V.card - 1).choose 2 := by
    have hltR : (k : ℝ) < (((V.card - 1).choose 2 : ℕ) : ℝ) := by
      have : 0 < (N_min / 2) ^ 2 * (n : ℝ) ^ 2 / 4 := by positivity
      rw [hcho2]; linarith
    exact_mod_cast hltR
  have hden1 : (V.card : ℝ) * ((V.card : ℝ) - 1) / 4 ≤ (V.card.choose 2 : ℝ) - (k : ℝ) := by
    have hsq1 : (N_min / 2) ^ 2 * (n : ℝ) ^ 2 ≤ (V.card : ℝ) * ((V.card : ℝ) - 1) :=
      hsq2.trans (mul_le_mul (by linarith) (by linarith) hV2_pos.le hV_pos.le)
    rw [hcho1]; linarith
  have hden2 : ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) / 4 ≤
      (((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ) := by rw [hcho2]; linarith
  have htail := modGreedyStepAvg_tail_le V C m k φ hV4 hm2 hC hk1 hφ hk2
  have hme_le : (m : ℝ) * Real.exp 1 ≤ (M_max * n) * Real.exp 1 :=
    mul_le_mul_of_nonneg_right hm_le (Real.exp_pos 1).le
  have hb1 : (((V.card - 1 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
      ((k : ℝ) * (((V.card.choose 2 : ℕ) : ℝ) - (k : ℝ))) ≤ 1 / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ V.card)]; push_cast
    calc (((V.card : ℝ) - 1) * (m : ℝ) * Real.exp 1) / ((k : ℝ) * ((V.card.choose 2 : ℝ) - (k : ℝ)))
        ≤ (((V.card : ℝ) - 1) * (m : ℝ) * Real.exp 1) /
            ((k : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hden1 hk_pos.le)
      _ = 4 * ((m : ℝ) * Real.exp 1) / ((k : ℝ) * (V.card : ℝ)) := by
          field_simp [hk_pos.ne', hV_pos.ne', hV1_pos.ne']
      _ ≤ 4 * ((M_max * n) * Real.exp 1) / ((16 * M_max * Real.exp 1 / N_min) * (N_min * n)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (mul_le_mul hk_large.1 hν_ge (by positivity) hk_pos.le)
      _ = 1 / 4 := by field_simp [hM.ne', (Real.exp_pos 1).ne', hN.ne', hn_pos.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  have hb2 : (((V.card - 2 : ℕ) : ℝ) * (m : ℝ) * Real.exp 1) /
      ((k : ℝ) * ((((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ))) ≤ 1 / 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ V.card)]; push_cast
    calc (((V.card : ℝ) - 2) * (m : ℝ) * Real.exp 1) /
            ((k : ℝ) * ((((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ)))
        ≤ (((V.card : ℝ) - 2) * (m : ℝ) * Real.exp 1) /
            ((k : ℝ) * (((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) / 4)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hden2 hk_pos.le)
      _ = 4 * ((m : ℝ) * Real.exp 1) / ((k : ℝ) * ((V.card : ℝ) - 1)) := by
          field_simp [hk_pos.ne', hV1_pos.ne', hV2_pos.ne']
      _ ≤ 4 * ((M_max * n) * Real.exp 1) /
            ((16 * M_max * Real.exp 1 / N_min) * ((N_min / 2) * n)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (mul_le_mul hk_large.1 hν1_ge (by positivity) hk_pos.le)
      _ = 1 / 2 := by field_simp [hM.ne', (Real.exp_pos 1).ne', hN.ne', hn_pos.ne']; ring
  have hbc : ((m : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ)) ≤ 1 / 2 := by
    calc ((m : ℝ) * Real.exp 1) / ((k : ℝ) * (C.card : ℝ))
        ≤ ((M_max * n) * Real.exp 1) / ((4 * M_max * Real.exp 1 / Q_min) * ((Q_min / 2) * n)) :=
          div_le_div₀ (by positivity) hme_le (by positivity)
            (mul_le_mul hk_large.2 hqt_ge (by positivity) hk_pos.le)
      _ = 1 / 2 := by field_simp [hM.ne', (Real.exp_pos 1).ne', hQ.ne', hn_pos.ne']; ring
  have hpos1 : 0 < (V.card.choose 2 : ℝ) - (k : ℝ) :=
    lt_of_lt_of_le (by positivity) hden1
  have hpos2 : 0 < (((V.card - 1).choose 2 : ℕ) : ℝ) - (k : ℝ) :=
    lt_of_lt_of_le (by positivity) hden2
  have hp1 := pow_le_pow_left₀ (by positivity) hb1 k
  have hp2 := pow_le_pow_left₀ (by positivity) hb2 k
  have hp3 := pow_le_pow_left₀ (by positivity) hbc k
  linarith

/-! ### 3. Asymptotic Rate Helpers -/

private lemma tendsto_ceil_rpow_tenth :
    Tendsto (fun n : ℕ ↦ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [h1.eventually_ge_atTop (b : ℝ)] with n hn
  exact_mod_cast hn.trans (Nat.le_ceil _)

private lemma tendsto_pow_mul_half_pow_ceil (p : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊)
      atTop (nhds 0) := by
  have hcomp :=
    (tendsto_pow_const_div_const_pow_of_one_lt (10 * p) (by norm_num : (1 : ℝ) < 2)).comp
      tendsto_ceil_rpow_tenth
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hcomp
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow10 : (n : ℝ) ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) ^ (10 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((n : ℝ) ^ ((1 : ℝ) / 10))) 10
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul hn_pos.le] at h1
    norm_num at h1; exact h1
  have hpowp : (n : ℝ) ^ p ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) ^ (10 * p) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hn_pos.le hpow10 p
  dsimp only [Function.comp_def]
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hpowp (by positivity)

private lemma tendsto_azuma_term :
    Tendsto (fun n : ℕ ↦
      Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
        (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2)))
      atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 5) / 288))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hpow.atTop_div_const (by norm_num : (0 : ℝ) < 288)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_ hexp
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hceil_le : (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10))]
  have hnum : (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 10)) 2, ← Real.rpow_mul hn_pos.le]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; norm_num
  have hden : 8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2 ≤
      288 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le 2
    have h2 : (2 * (n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 = 4 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith
  have hceil_pos : (0 : ℝ) < ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ := by
    linarith [Nat.le_ceil ((n : ℝ) ^ ((1 : ℝ) / 10))]
  rw [Real.exp_le_exp, neg_div]
  refine neg_le_neg ?_
  calc (n : ℝ) ^ ((3 : ℝ) / 5) / 288
      = (n : ℝ) ^ ((4 : ℝ) / 5) / (288 * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
        rw [div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub hn_pos]; norm_num
    _ ≤ (n : ℝ) ^ ((4 : ℝ) / 5) / (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2 /
          (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2) := by rw [hnum]

/-! ### 4. Fixed-`n` Differential Equation Bound and Main Concentration Theorems -/

private lemma modGreedy_trajectory_fixed_n {c κ σ N_min M_min M_max Q_min L R : ℝ}
    (hc : 0 < c) (hκ : 0 < κ) (hσ0 : 0 < σ) (hσ : σ < modGreedyTau0 c κ) (hσ_lt1 : σ < 1)
    (hN : 0 < N_min) (hM : 0 < M_min) (hQ : 0 < Q_min) (hMM : M_min < M_max)
    (hL : 0 < L) (hR : 1 ≤ R)
    (hN_rng : ∀ τ ∈ Icc 0 σ, 2 * N_min ≤ modGreedyN c κ τ ∧ modGreedyN c κ τ ≤ 1)
    (hQ_rng : ∀ τ ∈ Icc 0 σ, 2 * Q_min ≤ modGreedyQ c κ τ)
    (hM_rng : ∀ τ ∈ Icc 0 σ, 2 * M_min ≤ modGreedyM c κ τ ∧ modGreedyM c κ τ + 1 ≤ M_max)
    (hF_bound : ∀ z ∈ modGreedyDomain κ σ N_min M_min M_max Q_min,
      ∀ k, |modGreedyVecField κ z k| ≤ R)
    (hLip : ∀ k, LipschitzOnWith (Real.toNNReal L)
      (fun z ↦ modGreedyVecField κ z k) (modGreedyDomain κ σ N_min M_min M_max Q_min))
    {n : ℕ} (hn1 : 1 ≤ n) (hnc : c + 1 ≤ n) (hnκ : 1 / κ ≤ n)
    (hnM : 1 / M_min ≤ n) (hnN : 8 / N_min ≤ n) (hnQ : 2 / Q_min ≤ n)
    (hn4m : 8 * M_max / N_min ^ 2 ≤ n)
    (hk_sq : (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) / (n : ℝ) ^ 2 < (N_min / 2) ^ 2 / 4)
    (hk_l1 : 16 * M_max * Real.exp 1 / N_min ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ))
    (hk_l2 : 4 * M_max * Real.exp 1 / Q_min ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ))
    (htube : (3 * Real.exp L) * (n : ℝ) ^ (-(1 : ℝ) / 10) <
      min N_min (min M_min (min Q_min 1)))
    (heps_c :
      (max (32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3)
          ((2 * M_max / N_min) * (32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3) +
            12 * M_max / N_min ^ 2 + 16 * M_max / (N_min * Q_min) +
            M_max * (32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3) / Q_min +
            2 * M_max / Q_min ^ 2) + R) * (n : ℝ) ^ (-(9 : ℝ) / 10) < 1 / 2 ∧
      (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) * max 2 (mOf c n : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / 10) < 1 / 2) :
    1 - 2 * (2 : ℝ) * Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
          (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2)) -
        (2 : ℝ) * 1 * (n : ℝ) * (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) ≤
      (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            (3 * Real.exp L) * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
          |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            (3 * Real.exp L) * (n : ℝ) ^ ((9 : ℝ) / 10)} ∧
      (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            (3 * Real.exp L) * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
          |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            (3 * Real.exp L) * (n : ℝ) ^ ((9 : ℝ) / 10)} ≤ 1 := by
  have hMmax : 0 < M_max := hM.trans hMM
  set D := modGreedyDomain κ σ N_min M_min M_max Q_min
  set F := modGreedyVecField κ
  set C₀ := 32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3
  set C₁ := (2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2 +
    16 * M_max / (N_min * Q_min) + M_max * C₀ / Q_min + 2 * M_max / Q_min ^ 2
  set C_trend := max C₀ C₁
  have hC_trend_nn : 0 ≤ C_trend := le_trans (by positivity) (le_max_left _ _)
  set C : ℝ := 3 * Real.exp L
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have ⟨hm_le_cho, hq_pos⟩ := valid_params_of_large hc hκ hn1 hnc hnκ
  set m := mOf c n; set q := qOf κ n
  set μ := modGreedyMeasure n m q
  have : IsProbabilityMeasure μ := isProbabilityMeasure_modGreedyMeasure hm_le_cho hq_pos
  set ε : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 10)
  set k_n : ℕ := ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊
  set φ : ℝ := 3 * (k_n : ℝ); set θ : ℝ := max 2 (m : ℝ)
  set δ : ℝ := C_trend / (n : ℝ); set γ : ℝ := 3 * (1 / 2 : ℝ) ^ k_n
  have hk1 : 1 ≤ k_n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hφ_pos : 0 < φ := by positivity
  have hφ_ge2 : 2 ≤ φ := by
    have : (1 : ℝ) ≤ k_n := by exact_mod_cast hk1
    dsimp only [φ]; linarith
  have hk_small : (k_n : ℝ) ≤ (N_min / 2) ^ 2 * (n : ℝ) ^ 2 / 4 := by
    have h1 := (div_le_iff₀ (pow_pos hn_pos 2)).mp hk_sq.le; linarith
  let Y : Fin 2 → ℕ → AlgRun n q → ℝ :=
    fun j t ω ↦ if j = 0 then (vertCount ω t : ℝ) else (edgeCount ω t : ℝ)
  let y : ℝ → Fin 2 → ℝ := fun τ ↦ ![modGreedyN c κ τ, modGreedyM c κ τ]
  let yHat : Fin 2 → ℝ := ![1, c / 2]
  have hY_meas : ∀ j t, StronglyMeasurable[exposedFiltration n q t] (Y j t) := fun j t ↦ by
    fin_cases j
    · simpa [Y] using stronglyMeasurable_vertCount_exposed (n := n) (q := q) t
    · simpa [Y] using stronglyMeasurable_edgeCount_exposed (n := n) (q := q) t
  have hY_int : ∀ j t, Integrable (Y j t) μ := fun j t ↦ by
    fin_cases j
    · exact (integrable_vertCount hm_le_cho hq_pos t).2
    · exact (integrable_edgeCount hm_le_cho hq_pos t).2
  have hD_step : ∀ {t : ℕ} {ω : AlgRun n q}, ω ∈ (modGreedyRunPMF n m q hm_le_cho hq_pos).support →
      ((t : ℝ) / n, fun j ↦ Y j t ω / n) ∈ D →
      t < n ∧ 0 < edgeCount ω t ∧ 8 ≤ vertCount ω t ∧
      4 * edgeCount ω t ≤ vertCount ω t * (vertCount ω t - 1) ∧
      edgeCount ω t ≤ (vertCount ω t).choose 2 ∧ 1 ≤ colorCount ω t ∧
      N_min * n ≤ vertCount ω t ∧ (N_min / 2) * n ≤ (vertCount ω t : ℝ) - 1 ∧
      (N_min / 2) * n ≤ (vertCount ω t : ℝ) - 2 ∧ (edgeCount ω t : ℝ) ≤ M_max * n ∧
      (Q_min / 2) * n ≤ colorCount ω t ∧
      |(colorCount ω t : ℝ) / n - ((vertCount ω t : ℝ) / n + (t : ℝ) / n + κ - 1)| ≤ 1 / n := by
    intro t ω hω hmem
    rcases hmem with ⟨_, ht_lt, hN_lt, _, hM_lt, hM_gt, hQ_lt⟩
    simp only [Y, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hN_lt hM_lt hM_gt hQ_lt
    have ht_n : t < n := by
      exact_mod_cast (div_lt_one hn_pos).mp (lt_trans ht_lt (by linarith))
    have hν_ge : N_min * n ≤ vertCount ω t := ((lt_div_iff₀ hn_pos).mp hN_lt).le
    have hm_ge : M_min * n ≤ edgeCount ω t := ((lt_div_iff₀ hn_pos).mp hM_lt).le
    have hm_le' : (edgeCount ω t : ℝ) ≤ M_max * n := ((div_lt_iff₀ hn_pos).mp hM_gt).le
    have hm_pos : 0 < edgeCount ω t := by
      have h1 : 1 ≤ M_min * n := by have := (div_le_iff₀ hM).mp hnM; linarith
      exact_mod_cast (by linarith : (0 : ℝ) < edgeCount ω t)
    have h8Nn : 8 ≤ N_min * n := by have := (div_le_iff₀ hN).mp hnN; linarith
    have hν8 : 8 ≤ vertCount ω t := by exact_mod_cast (by linarith : (8 : ℝ) ≤ vertCount ω t)
    have hν1_ge : (N_min / 2) * n ≤ (vertCount ω t : ℝ) - 1 := by linarith
    have hν2_ge : (N_min / 2) * n ≤ (vertCount ω t : ℝ) - 2 := by linarith
    have h4m : 4 * edgeCount ω t ≤ vertCount ω t * (vertCount ω t - 1) := by
      have hmul : 8 * M_max ≤ N_min ^ 2 * n := by
        have := (div_le_iff₀ (pow_pos hN 2)).mp hn4m; linarith
      have hsq : (N_min * n) * ((N_min / 2) * n) ≤
          (vertCount ω t : ℝ) * ((vertCount ω t : ℝ) - 1) :=
        mul_le_mul hν_ge hν1_ge (by positivity) (by positivity)
      have h4mR : 4 * (edgeCount ω t : ℝ) ≤ (vertCount ω t : ℝ) * ((vertCount ω t : ℝ) - 1) := by
        calc 4 * (edgeCount ω t : ℝ) ≤ 4 * (M_max * n) := by linarith
          _ = (8 * M_max) * n / 2 := by ring
          _ ≤ (N_min ^ 2 * n) * n / 2 := by
              have := mul_le_mul_of_nonneg_right hmul hn_pos.le; linarith
          _ = (N_min * n) * ((N_min / 2) * n) := by ring
          _ ≤ (vertCount ω t : ℝ) * ((vertCount ω t : ℝ) - 1) := hsq
      have hsub : ((vertCount ω t * (vertCount ω t - 1) : ℕ) : ℝ) =
          (vertCount ω t : ℝ) * ((vertCount ω t : ℝ) - 1) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ vertCount ω t)]; ring
      exact_mod_cast (by rw [hsub]; push_cast; exact h4mR :
        ((4 * edgeCount ω t : ℕ) : ℝ) ≤ ((vertCount ω t * (vertCount ω t - 1) : ℕ) : ℝ))
    have hm2 : edgeCount ω t ≤ (vertCount ω t).choose 2 := by
      have hcho : 2 * (vertCount ω t).choose 2 = vertCount ω t * (vertCount ω t - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (vertCount ω t)).two_dvd
      omega
    have hne : (runState ω t).edges.Nonempty :=
      Finset.card_pos.mp (by simpa [edgeCount_eq] using hm_pos)
    have hq_idR : (colorCount ω t : ℝ) + n = t + vertCount ω t + q := by
      exact_mod_cast (modGreedy_before_stop hω ht_n.le hne).2.2
    have hq_fl1 : (q : ℝ) ≤ κ * n := by
      dsimp only [q]; rw [qOf_def]; exact Nat.floor_le (by positivity)
    have hq_fl2 : κ * n - 1 < (q : ℝ) := by
      dsimp only [q]; rw [qOf_def]; linarith [Nat.lt_floor_add_one (κ * n)]
    have hQ_diff : |(colorCount ω t : ℝ) / n - ((vertCount ω t : ℝ) / n + (t : ℝ) / n + κ - 1)| ≤
        1 / n := by
      have heq : (colorCount ω t : ℝ) / n - ((vertCount ω t : ℝ) / n + (t : ℝ) / n + κ - 1) =
          ((q : ℝ) - κ * n) / n := by field_simp [hn_pos.ne']; linarith
      rw [heq, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hn_pos.le
    have h2Qn : 2 ≤ Q_min * n := by have := (div_le_iff₀ hQ).mp hnQ; linarith
    have hqt_ge : (Q_min / 2) * n ≤ colorCount ω t := by
      have h2 : Q_min - 1 / n ≤ (colorCount ω t : ℝ) / n := by
        linarith [(abs_le.mp hQ_diff).1]
      have h3 := (le_div_iff₀ hn_pos).mp h2
      have h4 : (Q_min - 1 / n) * n = Q_min * n - 1 := by field_simp [hn_pos.ne']
      linarith
    have hq1 : 1 ≤ colorCount ω t := by exact_mod_cast (by linarith : (1 : ℝ) ≤ colorCount ω t)
    exact ⟨ht_n, hm_pos, hν8, h4m, hm2, hq1, hν_ge, hν1_ge, hν2_ge, hm_le', hqt_ge, hQ_diff⟩
  have hTrend : ∀ (t : ℕ) j, ∀ᵐ ω ∂μ, ((t : ℝ) / n, fun i ↦ Y i t ω / n) ∈ D →
      |μ[fun ω' ↦ Y j (t + 1) ω' - Y j t ω' | exposedFiltration n q t] ω -
        F ((t : ℝ) / n, fun i ↦ Y i t ω / n) j| ≤ δ := by
    intro t j
    by_cases ht : t < n
    · fin_cases j
      · simp only [Fin.zero_eta]
        have hsub_ce := condExp_sub (hY_int 0 (t + 1)) (hY_int 0 t) (exposedFiltration n q t)
        have hself_ce := condExp_of_stronglyMeasurable ((exposedFiltration n q).le t)
          (hY_meas 0 t) (hY_int 0 t)
        filter_upwards [modGreedy_support_ae hm_le_cho hq_pos, hsub_ce,
          modGreedy_condExp_step_eq hm_le_cho hq_pos ht (fun ν' _ ↦ (ν' : ℝ))] with
          ω hω hsub hce hmem
        obtain ⟨_, hm_pos, hν8, h4m, hm2, hq1, hν_ge, hν1_ge, _, hm_le', hqt_ge, hQ_diff⟩ :=
          hD_step hω hmem
        have hce_eq : μ[fun ω' ↦ Y 0 (t + 1) ω' - Y 0 t ω' | exposedFiltration n q t] ω =
            modGreedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
              (fun ν' _ ↦ (ν' : ℝ)) - (vertCount ω t : ℝ) := by
          have h1 : μ[fun ω' ↦ Y 0 (t + 1) ω' - Y 0 t ω' | exposedFiltration n q t] ω =
              μ[Y 0 (t + 1) | exposedFiltration n q t] ω - Y 0 t ω := by
            change μ[Y 0 (t + 1) - Y 0 t | exposedFiltration n q t] ω = _
            rw [hsub, Pi.sub_apply, hself_ce]
          rw [h1]
          have h2 : μ[Y 0 (t + 1) | exposedFiltration n q t] ω =
              modGreedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
                (fun ν' _ ↦ (ν' : ℝ)) := by
            rw [modGreedyStepAvg_def, pairsOn_def]
            exact hce hm_pos
          rw [h2]; rfl
        have hV2 : 2 ≤ (runState ω t).verts.card := by rw [← vertCount_eq]; omega
        have hm2' : edgeCount ω t ≤ (runState ω t).verts.card.choose 2 := by
          rw [← vertCount_eq]; exact hm2
        have hq1' : 1 ≤ (runState ω t).colors.card := by rw [← colorCount_eq]; exact hq1
        rw [hce_eq, modGreedyStepAvg_verts _ _ _ hV2 hm2' hq1', ← vertCount_eq]
        simp only [F, modGreedyVecField, modGreedySystemF_zero, Y, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide]
        rw [show 2 * ((edgeCount ω t : ℝ) / n) / ((vertCount ω t : ℝ) / n) =
            2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ) by field_simp [hn_pos.ne'],
          show (vertCount ω t : ℝ) - 2 + isoProb (vertCount ω t) (edgeCount ω t) -
            (vertCount ω t : ℝ) -
            (Real.exp (-(2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ))) - 2) =
            isoProb (vertCount ω t) (edgeCount ω t) -
              Real.exp (-(2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ))) by ring]
        have hQ_ge' : Q_min ≤ (vertCount ω t : ℝ) / n + (t : ℝ) / n + κ - 1 := by
          simpa [Y] using hmem.2.2.2.2.2.2.le
        exact (modGreedy_drift_error hN hMmax hQ hn1 hν8 h4m hq1 hν_ge hν1_ge hm_le'
          hQ_ge' hqt_ge hQ_diff).1.trans (div_le_div_of_nonneg_right (le_max_left C₀ C₁) hn_pos.le)
      · simp only [Fin.mk_one]
        have hsub_ce := condExp_sub (hY_int 1 (t + 1)) (hY_int 1 t) (exposedFiltration n q t)
        have hself_ce := condExp_of_stronglyMeasurable ((exposedFiltration n q).le t)
          (hY_meas 1 t) (hY_int 1 t)
        filter_upwards [modGreedy_support_ae hm_le_cho hq_pos, hsub_ce,
          modGreedy_condExp_step_eq hm_le_cho hq_pos ht (fun _ μ' ↦ (μ' : ℝ))] with
          ω hω hsub hce hmem
        obtain ⟨_, hm_pos, hν8, h4m, hm2, hq1, hν_ge, hν1_ge, _, hm_le', hqt_ge, hQ_diff⟩ :=
          hD_step hω hmem
        have hce_eq : μ[fun ω' ↦ Y 1 (t + 1) ω' - Y 1 t ω' | exposedFiltration n q t] ω =
            modGreedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
              (fun _ μ' ↦ (μ' : ℝ)) - (edgeCount ω t : ℝ) := by
          have h1 : μ[fun ω' ↦ Y 1 (t + 1) ω' - Y 1 t ω' | exposedFiltration n q t] ω =
              μ[Y 1 (t + 1) | exposedFiltration n q t] ω - Y 1 t ω := by
            change μ[Y 1 (t + 1) - Y 1 t | exposedFiltration n q t] ω = _
            rw [hsub, Pi.sub_apply, hself_ce]
          rw [h1]
          have h2 : μ[Y 1 (t + 1) | exposedFiltration n q t] ω =
              modGreedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
                (fun _ μ' ↦ (μ' : ℝ)) := by
            rw [modGreedyStepAvg_def, pairsOn_def]
            exact hce hm_pos
          rw [h2]; rfl
        have hV3 : 3 ≤ (runState ω t).verts.card := by rw [← vertCount_eq]; omega
        have hm2' : edgeCount ω t ≤ (runState ω t).verts.card.choose 2 := by
          rw [← vertCount_eq]; exact hm2
        have hq1' : 1 ≤ (runState ω t).colors.card := by rw [← colorCount_eq]; exact hq1
        rw [hce_eq, modGreedyStepAvg_edges _ _ _ hV3 hm2' hq1', ← vertCount_eq, ← colorCount_eq]
        simp only [F, modGreedyVecField, modGreedySystemF_one, Y, ↓reduceIte,
          show (1 : Fin 2) ≠ 0 by decide]
        rw [show 2 * ((edgeCount ω t : ℝ) / n) / ((vertCount ω t : ℝ) / n) =
            2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ) by field_simp [hn_pos.ne']]
        have hQ_ge' : Q_min ≤ (vertCount ω t : ℝ) / n + (t : ℝ) / n + κ - 1 := by
          simpa [Y] using hmem.2.2.2.2.2.2.le
        have herr := (modGreedy_drift_error hN hMmax hQ hn1 hν8 h4m hq1 hν_ge hν1_ge hm_le'
          hQ_ge' hqt_ge hQ_diff).2
        have hsimp : (edgeCount ω t : ℝ) -
            (2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ) +
              2 * (edgeCount ω t : ℝ) / ((vertCount ω t : ℝ) - 1) *
                (1 - isoProb (vertCount ω t) (edgeCount ω t)) -
              2 * (2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ)) /
                ((vertCount ω t : ℝ) - 1)) * (1 - 1 / (colorCount ω t : ℝ)) -
            (edgeCount ω t : ℝ) / (colorCount ω t : ℝ) *
              (1 - isoProb (vertCount ω t) (edgeCount ω t)) - (edgeCount ω t : ℝ) =
            -(2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ) +
              2 * (edgeCount ω t : ℝ) / ((vertCount ω t : ℝ) - 1) *
                (1 - isoProb (vertCount ω t) (edgeCount ω t)) -
              2 * (2 * (edgeCount ω t : ℝ) / (vertCount ω t : ℝ)) /
                ((vertCount ω t : ℝ) - 1)) * (1 - 1 / (colorCount ω t : ℝ)) -
            (edgeCount ω t : ℝ) / (colorCount ω t : ℝ) *
              (1 - isoProb (vertCount ω t) (edgeCount ω t)) := by ring
        rw [hsimp]
        exact herr.trans (div_le_div_of_nonneg_right (le_max_right C₀ C₁) hn_pos.le)
    · filter_upwards with ω hmem
      exfalso
      have h1 : 1 ≤ (t : ℝ) / n := (one_le_div hn_pos).mpr (by exact_mod_cast (not_lt.mp ht))
      linarith [hmem.2.1]
  have hStep_abs : ∀ (t : ℕ) j, ∀ᵐ ω ∂μ, ((t : ℝ) / n, fun i ↦ Y i t ω / n) ∈ D →
      |Y j (t + 1) ω - Y j t ω| ≤ θ := by
    intro t j
    filter_upwards [modGreedy_support_ae hm_le_cho hq_pos] with ω hω hmem
    have ⟨h1, h2⟩ := modGreedy_step_abs_bounds hω (hD_step hω hmem).1
    fin_cases j
    · exact h1.trans (le_max_left _ _)
    · exact h2.trans (le_max_right _ _)
  have hStep_prob : ∀ (t : ℕ) j, ∀ᵐ ω ∂μ, ((t : ℝ) / n, fun i ↦ Y i t ω / n) ∈ D →
      μ[{ω' | φ < |Y j (t + 1) ω' - Y j t ω'|}.indicator (fun _ ↦ (1 : ℝ)) |
        exposedFiltration n q t] ω ≤ γ := by
    intro t j
    by_cases ht : t < n
    · let f : AlgRun n q → ℝ :=
        {ω' | φ < |Y j (t + 1) ω' - Y j t ω'|}.indicator (fun _ ↦ (1 : ℝ))
      let g : ℕ → ℕ → AlgRun n q → ℝ := fun ν₀ m₀ ω' ↦
        if j = 0 then if φ < |(vertCount ω' (t + 1) : ℝ) - (ν₀ : ℝ)| then (1 : ℝ) else 0
        else if φ < |(edgeCount ω' (t + 1) : ℝ) - (m₀ : ℝ)| then (1 : ℝ) else 0
      have hfreeze : ∀ ν₀ m₀ : ℕ, ∀ᵐ ω ∂μ,
          vertCount ω t = ν₀ ∧ edgeCount ω t = m₀ →
            μ[f | exposedFiltration n q t] ω = μ[g ν₀ m₀ | exposedFiltration n q t] ω := by
        intro ν₀ m₀
        let S : Set (AlgRun n q) := {ω' | vertCount ω' t = ν₀ ∧ edgeCount ω' t = m₀}
        have hS_meas : MeasurableSet[exposedFiltration n q t] S := by
          have hS_eq : S =
              ((fun ω' : AlgRun n q ↦ (vertCount ω' t : ℝ)) ⁻¹' {(ν₀ : ℝ)}) ∩
              ((fun ω' : AlgRun n q ↦ (edgeCount ω' t : ℝ)) ⁻¹' {(m₀ : ℝ)}) := by
            ext ω'
            simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff, Nat.cast_inj]
          rw [hS_eq]
          exact ((stronglyMeasurable_vertCount_exposed (n := n) (q := q) t).measurable
            (measurableSet_singleton _)).inter
            ((stronglyMeasurable_edgeCount_exposed (n := n) (q := q) t).measurable
              (measurableSet_singleton _))
        have hind_eq : S.indicator f = S.indicator (g ν₀ m₀) := by
          ext ω'
          by_cases hω' : ω' ∈ S
          · rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω']
            rcases hω' with ⟨hνeq, hmeq⟩
            dsimp only [f, g, Y]
            rw [Set.indicator_apply]
            simp only [Set.mem_ofPred_eq]
            fin_cases j
            · simp only [Fin.zero_eta, ↓reduceIte]; rw [hνeq]
            · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; rw [hmeq]
          · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω']
        have h1 := condExp_indicator (integrable_modGreedyMeasure hm_le_cho hq_pos f) hS_meas
        have h2 := condExp_indicator (integrable_modGreedyMeasure hm_le_cho hq_pos (g ν₀ m₀))
          hS_meas
        filter_upwards [h1, h2] with ω h1ω h2ω hωS
        have hωS' : ω ∈ S := hωS
        have h3 : S.indicator (μ[f | exposedFiltration n q t]) ω =
            S.indicator (μ[g ν₀ m₀ | exposedFiltration n q t]) ω := by rw [← h1ω, ← h2ω, hind_eq]
        rw [Set.indicator_of_mem hωS', Set.indicator_of_mem hωS'] at h3
        exact h3
      have hce_all : ∀ ν₀ m₀ : ℕ, ∀ᵐ ω ∂μ, 0 < edgeCount ω t →
          μ[g ν₀ m₀ | exposedFiltration n q t] ω =
            modGreedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
              (fun ν' μ' ↦ if j = 0 then
                (if φ < |(ν' : ℝ) - (ν₀ : ℝ)| then 1 else 0)
              else (if φ < |(μ' : ℝ) - (m₀ : ℝ)| then 1 else 0)) := fun ν₀ m₀ ↦ by
        filter_upwards [modGreedy_condExp_step_eq hm_le_cho hq_pos ht (fun ν' μ' ↦
          if j = 0 then (if φ < |(ν' : ℝ) - (ν₀ : ℝ)| then (1 : ℝ) else 0)
          else (if φ < |(μ' : ℝ) - (m₀ : ℝ)| then (1 : ℝ) else 0))] with ω hce hpos
        rw [modGreedyStepAvg_def, pairsOn_def]
        exact hce hpos
      filter_upwards [modGreedy_support_ae hm_le_cho hq_pos,
        ae_all_iff.mpr fun ν₀ ↦ ae_all_iff.mpr fun m₀ ↦ hfreeze ν₀ m₀,
        ae_all_iff.mpr fun ν₀ ↦ ae_all_iff.mpr fun m₀ ↦ hce_all ν₀ m₀] with
        ω hω hfr hce hmem
      obtain ⟨_, hm_pos, hν8, _, hm2, hq1, hν_ge, hν1_ge, hν2_ge, hm_le', hqt_ge, _⟩ :=
        hD_step hω hmem
      have hstep_eq : μ[f | exposedFiltration n q t] ω =
          modGreedyStepAvg (runState ω t).verts (runState ω t).colors (edgeCount ω t)
            (fun ν' μ' ↦ if j = 0 then
              (if φ < |(ν' : ℝ) - (vertCount ω t : ℝ)| then 1 else 0)
            else (if φ < |(μ' : ℝ) - (edgeCount ω t : ℝ)| then 1 else 0)) :=
        (hfr (vertCount ω t) (edgeCount ω t) ⟨rfl, rfl⟩).trans
          (hce (vertCount ω t) (edgeCount ω t) hm_pos)
      change μ[f | exposedFiltration n q t] ω ≤ γ
      rw [hstep_eq]
      fin_cases j
      · simp only [Fin.zero_eta, ↓reduceIte, vertCount_eq]
        have hV2 : 2 ≤ (runState ω t).verts.card := by rw [← vertCount_eq]; omega
        rw [modGreedyStepAvg_verts_tail_zero _ _ _ _ hV2 hφ_ge2]; positivity
      · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        have hV4 : 4 ≤ (runState ω t).verts.card := by rw [← vertCount_eq]; omega
        have hm2' : edgeCount ω t ≤ (runState ω t).verts.card.choose 2 := by
          rw [← vertCount_eq]; exact hm2
        have hq1' : 1 ≤ (runState ω t).colors.card := by rw [← colorCount_eq]; exact hq1
        exact modGreedy_tail_eval_le hn1 hN hMmax hQ hV4 hm2' hq1' hk1 le_rfl
          (vertCount_eq ω t ▸ hν_ge) (vertCount_eq ω t ▸ hν1_ge) (vertCount_eq ω t ▸ hν2_ge)
          hm_le' (colorCount_eq ω t ▸ hqt_ge) hk_small ⟨hk_l1, hk_l2⟩
    · filter_upwards with ω hmem
      exfalso
      have h1 : 1 ≤ (t : ℝ) / n := (one_le_div hn_pos).mpr (by exact_mod_cast (not_lt.mp ht))
      linarith [hmem.2.1]
  have hInit : ∀ᵐ ω ∂μ, ∀ j, |Y j 0 ω - yHat j * n| ≤ ε * n := by
    filter_upwards [modGreedy_support_ae hm_le_cho hq_pos] with ω hω j
    have ⟨hcard, h0, _⟩ := modGreedy_support_props hω
    have hεn_ge1 : 1 ≤ ε * n := by
      have heq : ε * n = (n : ℝ) ^ ((9 : ℝ) / 10) := by
        dsimp only [ε]; nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [heq]; exact Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    fin_cases j
    · simp only [Fin.zero_eta, Y, ↓reduceIte, yHat, Matrix.cons_val_zero, one_mul, vertCount_eq,
        h0, initState_verts, Finset.card_univ, Fintype.card_fin, sub_self, abs_zero]
      positivity
    · simp only [Fin.mk_one, Y, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, yHat,
        Matrix.cons_val_one, Matrix.cons_val_zero, edgeCount_eq, h0, card_initState_edges, hcard]
      have hfl1 : (m : ℝ) ≤ c * n / 2 := by
        dsimp only [m]; rw [mOf_def]; exact Nat.floor_le (by positivity)
      have hfl2 : c * n / 2 - 1 < (m : ℝ) := by
        dsimp only [m]; rw [mOf_def]; linarith [Nat.lt_floor_add_one (c * n / 2)]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ : |(m : ℝ) - c / 2 * (n : ℝ)| ≤ 1).trans hεn_ge1
  have hy0 : y 0 = yHat := by
    ext j; fin_cases j
    · simp [y, yHat, modGreedyN_zero hc hκ]
    · simp [y, yHat, modGreedyM_zero hc hκ]
  have hy_deriv : ∀ τ ∈ Icc 0 σ, HasDerivWithinAt y (F (τ, y τ)) (Icc 0 σ) τ := fun τ hτ ↦
    hasDerivWithinAt_modGreedySystem hc hκ hσ0.le hσ hτ
  have hy_dist : ∀ τ ∈ Ico 0 σ, ∀ w : Fin 2 → ℝ,
      (∀ j, |w j - y τ j| < 3 * Real.exp (L * 1) * ε) → (τ, w) ∈ D := by
    intro τ hτ w hw
    have hτ_icc := Ico_subset_Icc_self hτ
    have hNτ := hN_rng τ hτ_icc; have hQτ := hQ_rng τ hτ_icc; have hMτ := hM_rng τ hτ_icc
    have h0b := abs_lt.mp (by simpa [y, C, mul_one] using hw 0 : |w 0 - modGreedyN c κ τ| < C * ε)
    have h1b := abs_lt.mp (by simpa [y, C, mul_one] using hw 1 : |w 1 - modGreedyM c κ τ| < C * ε)
    have hminN : C * ε < N_min := lt_of_lt_of_le htube (min_le_left _ _)
    have hminM : C * ε < M_min := lt_of_lt_of_le htube ((min_le_right _ _).trans (min_le_left _ _))
    have hminQ : C * ε < Q_min :=
      lt_of_lt_of_le htube ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmin1 : C * ε < 1 :=
      lt_of_lt_of_le htube ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [modGreedyQ_def] at hQτ
    refine ⟨by linarith [hτ.1], by linarith [hτ.2, hσ_lt1], by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  have hε_ineq : (δ + γ * θ) * min 1 L⁻¹ + R / n < ε := by
    have h1 : (δ + γ * θ) * min 1 L⁻¹ + R / n ≤ (C_trend + R) / n + γ * θ := by
      have hle := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) L⁻¹)
        (by positivity : 0 ≤ δ + γ * θ)
      dsimp only [δ] at hle ⊢
      linarith [add_div C_trend R (n : ℝ)]
    have hε_pos : 0 < ε := by positivity
    have h2 : (C_trend + R) / n < ε / 2 := by
      have hmul : (C_trend + R) / n = (C_trend + R) * (n : ℝ) ^ (-(9 : ℝ) / 10) * ε := by
        dsimp only [ε]; rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [hmul]
      have := mul_lt_mul_of_pos_right heps_c.1 hε_pos; linarith
    have h3 : γ * θ < ε / 2 := by
      have hinv : (n : ℝ) ^ ((1 : ℝ) / 10) * ε = 1 := by
        dsimp only [ε]; rw [← Real.rpow_add hn_pos]; norm_num
      have := mul_lt_mul_of_pos_right heps_c.2 hε_pos
      rw [mul_assoc, hinv, mul_one] at this; linarith
    linarith
  have hwarnke := warnke_differential_equation_method (a := 2) (n := n) (μ := μ)
    (ℱ := exposedFiltration n q) hn1 hL hR zero_lt_one (by positivity) (by positivity)
    hφ_pos (by positivity) hσ0.le hσ_lt1.le hLip hF_bound hY_meas hY_int
    hTrend hStep_abs hStep_prob hInit hy0 hy_deriv hy_dist hε_ineq
  have hεn : 3 * Real.exp (L * 1) * ε * n = C * (n : ℝ) ^ ((9 : ℝ) / 10) := by
    dsimp only [C, ε]; rw [mul_one, mul_assoc]; congr 1
    nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
  have hset_eq : {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊, ∀ j : Fin 2,
        |Y j t ω - y ((t : ℝ) / n) j * n| < 3 * Real.exp (L * 1) * ε * n} =
      {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
        |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
          C * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
        |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
          C * (n : ℝ) ^ ((9 : ℝ) / 10)} := by
    ext ω; simp only [Set.mem_ofPred_eq, hεn]
    refine ⟨fun h t ht ↦ ⟨by simpa [Y, y] using h t ht 0, by simpa [Y, y] using h t ht 1⟩,
      fun h t ht j ↦ ?_⟩
    fin_cases j
    · simpa [Fin.zero_eta, Y, y] using (h t ht).1
    · simpa [Fin.mk_one, Y, y] using (h t ht).2
  rw [hset_eq] at hwarnke
  have hlb_eq :
      1 - 2 * (2 : ℝ) * Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
            (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2)) -
          (2 : ℝ) * 1 * (n : ℝ) * (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) =
      1 - 2 * ((2 : ℕ) : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2) / (8 * 1 * φ ^ 2)) -
        ((2 : ℕ) : ℝ) * 1 * (n : ℝ) * γ := by
    dsimp only [ε, k_n, φ, γ]; norm_num
  exact ⟨hlb_eq.symm ▸ hwarnke, measureReal_le_one⟩

/-- Simultaneous trajectory concentration (`\eqref{sol2}`, `main.tex:679-683`): for any `c > 0`,
`κ > 0`, and `0 < σ < modGreedyTau0 c κ`, there exists `C > 0` such that with high probability
both `|vertCount ω t - modGreedyN c κ (t / n) * n| < C * n ^ (9 / 10)` and
`|edgeCount ω t - modGreedyM c κ (t / n) * n| < C * n ^ (9 / 10)` hold uniformly for
`t ≤ ⌊σ * n⌋₊`. -/
theorem modGreedy_trajectory_whp {c κ σ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hσ0 : 0 < σ) (hσ : σ < modGreedyTau0 c κ) :
    ∃ C > 0, Filter.Tendsto
      (fun n ↦ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
          |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)})
      Filter.atTop (nhds 1) := by
  have hσ_lt1 : σ < 1 := hσ.trans (modGreedyTau0_mem hc hκ).2
  obtain ⟨N_min, M_min, M_max, Q_min, hN, hM, hQ, hMM, hN_rng, hQ_rng, hM_rng⟩ :=
    exists_domain_params hc hκ hσ0 hσ
  obtain ⟨L, R, hL, hR, hF_bound, hLip⟩ := modGreedyVecField_bound_and_lip (κ := κ) (σ := σ)
    hN hM hQ hMM
  set C₀ := 32 * M_max / N_min ^ 2 + 8 * M_max ^ 2 / N_min ^ 3
  set C₁ := (2 * M_max / N_min) * C₀ + 12 * M_max / N_min ^ 2 +
    16 * M_max / (N_min * Q_min) + M_max * C₀ / Q_min + 2 * M_max / Q_min ^ 2
  set C_trend := max C₀ C₁
  set C : ℝ := 3 * Real.exp L
  refine ⟨C, by positivity, ?_⟩
  let lb : ℕ → ℝ := fun n ↦
    1 - 2 * (2 : ℝ) * Real.exp (-((n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
      (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2)) -
    (2 : ℝ) * 1 * (n : ℝ) * (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊)
  have hlb_tendsto : Tendsto lb atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 * (2 : ℝ) * Real.exp (-((n : ℝ) *
        ((n : ℝ) ^ (-(1 : ℝ) / 10)) ^ 2) /
        (8 * 1 * (3 * (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) ^ 2))) atTop (nhds 0) := by
      simpa using tendsto_azuma_term.const_mul (2 * (2 : ℝ))
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * 1 * (n : ℝ) *
        (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊)) atTop (nhds 0) := by
      have h := (tendsto_pow_mul_half_pow_ceil 1).const_mul (6 : ℝ)
      rw [mul_zero] at h
      exact h.congr fun n ↦ by ring
    simpa [lb] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2
  have hnat_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have heps_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
    simpa [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnat_top
  have h910_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(9 : ℝ) / 10)) atTop (nhds 0) := by
    simpa [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hnat_top
  have hceil_top : Tendsto (fun n : ℕ ↦ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ)) atTop atTop :=
    hnat_top.comp tendsto_ceil_rpow_tenth
  have hk_sq_zero : Tendsto (fun n : ℕ ↦ (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(19 : ℝ) / 10)) atTop (nhds 0) := by
      simpa [neg_div] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 10)).comp hnat_top).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hceil_le : (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10))]
    calc (⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊ : ℝ) / (n : ℝ) ^ 2
        ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 10)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hceil_le (by positivity)
      _ = 2 * (n : ℝ) ^ (-(19 : ℝ) / 10) := by
          rw [mul_div_assoc, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]; norm_num
  have hgam_theta_zero : Tendsto (fun n : ℕ ↦
      (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) * max 2 (mOf c n : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / 10)) atTop (nhds 0) := by
    have h2 : Tendsto (fun n : ℕ ↦
        3 * (2 + c) * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊))
        atTop (nhds 0) := by
      have h := (tendsto_pow_mul_half_pow_ceil 2).const_mul (3 * (2 + c))
      rwa [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm_le : (mOf c n : ℝ) ≤ c * n / 2 := by rw [mOf_def]; exact Nat.floor_le (by positivity)
    have hth : max 2 (mOf c n : ℝ) ≤ (2 + c) * n := max_le (by nlinarith) (by nlinarith)
    have hr_le : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ n := by
      calc (n : ℝ) ^ ((1 : ℝ) / 10) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = n := Real.rpow_one _
    calc (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) * max 2 (mOf c n : ℝ) *
            (n : ℝ) ^ ((1 : ℝ) / 10)
        ≤ (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) * ((2 + c) * n) * n := by gcongr
      _ = 3 * (2 + c) * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) := by ring
  have h_tube : ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (-(1 : ℝ) / 10) < min N_min (min M_min (min Q_min 1)) := by
    have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
      simpa using heps_zero.const_mul C
    exact hlim.eventually (gt_mem_nhds (lt_min hN (lt_min hM (lt_min hQ zero_lt_one))))
  have h_eps_cond : ∀ᶠ n : ℕ in atTop,
      (C_trend + R) * (n : ℝ) ^ (-(9 : ℝ) / 10) < 1 / 2 ∧
      (3 * (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ((1 : ℝ) / 10)⌉₊) * max 2 (mOf c n : ℝ) *
        (n : ℝ) ^ ((1 : ℝ) / 10) < 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ ↦ (C_trend + R) * (n : ℝ) ^ (-(9 : ℝ) / 10)) atTop (nhds 0) := by
      simpa using h910_zero.const_mul (C_trend + R)
    exact (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hgam_theta_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      lb n ≤ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
          |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} ∧
      (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
          |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1,
      hnat_top.eventually_ge_atTop (c + 1),
      hnat_top.eventually_ge_atTop (1 / κ),
      hnat_top.eventually_ge_atTop (1 / M_min),
      hnat_top.eventually_ge_atTop (8 / N_min),
      hnat_top.eventually_ge_atTop (2 / Q_min),
      hnat_top.eventually_ge_atTop (8 * M_max / N_min ^ 2),
      hk_sq_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (N_min / 2) ^ 2 / 4)),
      hceil_top.eventually_ge_atTop (16 * M_max * Real.exp 1 / N_min),
      hceil_top.eventually_ge_atTop (4 * M_max * Real.exp 1 / Q_min),
      h_tube, h_eps_cond] with
      n hn1 hnc hnκ hnM hnN hnQ hn4m hk_sq hk_l1 hk_l2 htube heps_c
    exact modGreedy_trajectory_fixed_n hc hκ hσ0 hσ hσ_lt1 hN hM hQ hMM hL hR
      hN_rng hQ_rng hM_rng hF_bound hLip hn1 hnc hnκ hnM hnN hnQ hn4m hk_sq hk_l1 hk_l2
      htube heps_c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tendsto tendsto_const_nhds
    (hev_lb.mono fun _ h ↦ h.1) (hev_lb.mono fun _ h ↦ h.2)

/-- Final matching size concentration for MODIFIED GREEDY (`main.tex:283-288, 683-687`): for all
`c > 0`, `κ > 0`, and `η > 0`, with high probability
`|finalMatchingSize ω / n - (1 - modGreedyTau0 c κ)| < η`. -/
theorem modGreedy_finalMatchingSize_whp {c κ η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hη : 0 < η) :
    Filter.Tendsto
      (fun n ↦ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - (1 - modGreedyTau0 c κ)| < η})
      Filter.atTop (nhds 1) := by
  set τ₀ := modGreedyTau0 c κ
  have ⟨hτ₀_half, hτ₀_lt1⟩ := modGreedyTau0_mem hc hκ
  have hτ₀_pos : 0 < τ₀ := by linarith
  have hcontN := continuousOn_modGreedyN_tau0 hc hκ
  have hcontM := continuousOn_modGreedyM_tau0 hc hκ
  have hN_ev : ∀ᶠ τ in 𝓝[Icc 0 τ₀] τ₀, modGreedyN c κ τ < η / 3 :=
    (hcontN τ₀ (right_mem_Icc.mpr hτ₀_pos.le)).eventually
      (gt_mem_nhds (by rw [modGreedyN_tau0 hc hκ]; linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hN_ev
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hN_ev
  set σ : ℝ := τ₀ - min (τ₀ / 2) (min (δ / 2) (η / 4))
  have hmin_pos : 0 < min (τ₀ / 2) (min (δ / 2) (η / 4)) :=
    lt_min (half_pos hτ₀_pos) (lt_min (half_pos hδ_pos) (by linarith))
  have hσ0 : 0 < σ := by linarith [min_le_left (τ₀ / 2) (min (δ / 2) (η / 4))]
  have hσ_lt : σ < τ₀ := by linarith
  have hσ_diff : τ₀ - σ < η / 3 := by
    linarith [(min_le_right (τ₀ / 2) (min (δ / 2) (η / 4))).trans (min_le_right (δ / 2) (η / 4))]
  have hNσ_lt : modGreedyN c κ σ < η / 3 := by
    refine hδ_spec ?_ ⟨hσ0.le, hσ_lt.le⟩
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [(min_le_right (τ₀ / 2) (min (δ / 2) (η / 4))).trans (min_le_left (δ / 2) (η / 4))]
  have hMσ_pos : 0 < modGreedyM c κ σ := by
    rw [modGreedyM_def]
    have h1 := modGreedyN_pos_of_lt_tau0 hc hκ hσ0.le hσ_lt
    have h2 := modGreedyQ_pos hc hκ hσ0.le hσ_lt.le
    positivity
  obtain ⟨C, _, hTraj⟩ := modGreedy_trajectory_whp hc hκ hσ0 hσ_lt
  have hnat_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht_tendsto : Tendsto (fun n : ℕ ↦ (⌊σ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (nhds σ) := by
    have h1 : Tendsto (fun n : ℕ ↦ σ - 1 / (n : ℝ)) atTop (nhds σ) := by
      simpa using (tendsto_const_nhds (x := σ)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
      linarith [Nat.lt_floor_add_one (σ * (n : ℝ))]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))
  have ht_within : Tendsto (fun n : ℕ ↦ (⌊σ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝[Icc 0 τ₀] σ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tendsto <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact ⟨by positivity,
        ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (Nat.floor_le (by positivity))).trans hσ_lt.le⟩
  have hNt_ev : ∀ᶠ n : ℕ in atTop, modGreedyN c κ ((⌊σ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) < η / 3 :=
    ((hcontN σ ⟨hσ0.le, hσ_lt.le⟩).tendsto.comp ht_within).eventually (gt_mem_nhds hNσ_lt)
  have hMt_ev : ∀ᶠ n : ℕ in atTop,
      modGreedyM c κ σ / 2 < modGreedyM c κ ((⌊σ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) :=
    ((hcontM σ ⟨hσ0.le, hσ_lt.le⟩).tendsto.comp ht_within).eventually
      (lt_mem_nhds (half_lt_self hMσ_pos))
  have hC_zero : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 : ℝ) / 10)) atTop (nhds 0) := by
    simpa [neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hnat_top).const_mul C
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
          |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
          |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
            C * (n : ℝ) ^ ((9 : ℝ) / 10)} ≤
      (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - (1 - τ₀)| < η} ∧
      (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - (1 - τ₀)| < η} ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1,
      hnat_top.eventually_ge_atTop (c + 1),
      hnat_top.eventually_ge_atTop (1 / κ),
      hnat_top.eventually_gt_atTop (3 / η),
      hNt_ev, hMt_ev,
      hC_zero.eventually (gt_mem_nhds (half_pos hMσ_pos)),
      hC_zero.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with
      n hn1 hnc hnκ hnη hNt hMt hCM hCη
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have ⟨hm_le_cho, hq_pos⟩ := valid_params_of_large hc hκ hn1 hnc hnκ
    have : IsProbabilityMeasure (modGreedyMeasure n (mOf c n) (qOf κ n)) :=
      isProbabilityMeasure_modGreedyMeasure hm_le_cho hq_pos
    set μ := modGreedyMeasure n (mOf c n) (qOf κ n)
    set G := {ω : AlgRun n (qOf κ n) | ∀ t ≤ ⌊σ * (n : ℝ)⌋₊,
      |(vertCount ω t : ℝ) - modGreedyN c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
        C * (n : ℝ) ^ ((9 : ℝ) / 10) ∧
      |(edgeCount ω t : ℝ) - modGreedyM c κ ((t : ℝ) / (n : ℝ)) * (n : ℝ)| <
        C * (n : ℝ) ^ ((9 : ℝ) / 10)}
    set S := (modGreedyRunPMF n (mOf c n) (qOf κ n) hm_le_cho hq_pos).support
    have hGS_ae : (G ∩ S : Set (AlgRun n (qOf κ n))) =ᵐ[μ] G := by
      filter_upwards [modGreedy_support_ae hm_le_cho hq_pos] with ω hω
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
    refine ⟨?_, measureReal_le_one⟩
    rw [← measureReal_congr hGS_ae]
    refine measureReal_mono fun ω ⟨hG, hω⟩ ↦ ?_
    set t := ⌊σ * (n : ℝ)⌋₊
    have ht_le_σn : (t : ℝ) ≤ σ * n := Nat.floor_le (by positivity)
    have ht_le_n : t ≤ n := by
      have : (t : ℝ) ≤ n :=
        ht_le_σn.trans (mul_le_of_le_one_left hn_pos.le (hσ_lt.le.trans hτ₀_lt1.le))
      exact_mod_cast this
    have ht_gt : σ * n - 1 < (t : ℝ) := by linarith [Nat.lt_floor_add_one (σ * (n : ℝ))]
    have ⟨hV_err, hE_err⟩ := hG t le_rfl
    have hpow_div : C * (n : ℝ) ^ ((9 : ℝ) / 10) / n = C * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
      rw [mul_div_assoc]; congr 1
      nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_sub hn_pos]; norm_num
    have hE_pos : 0 < edgeCount ω t := by
      have h1 := (abs_lt.mp hE_err).1
      have hmul : C * (n : ℝ) ^ (-(1 : ℝ) / 10) * n = C * (n : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [← hpow_div, div_mul_cancel₀ _ hn_pos.ne']
      have h2 : (modGreedyM c κ ((t : ℝ) / n) - C * (n : ℝ) ^ (-(1 : ℝ) / 10)) * n <
          (edgeCount ω t : ℝ) := by linarith
      exact_mod_cast (mul_pos (by linarith) hn_pos).trans h2
    have hne : (runState ω t).edges.Nonempty :=
      Finset.card_pos.mp (by simpa [edgeCount_eq] using hE_pos)
    have hbefR : (vertCount ω t : ℝ) + t + matchingCount ω t = n := by
      exact_mod_cast (modGreedy_before_stop hω ht_le_n hne).1
    have ⟨hb1, hb2⟩ := modGreedy_finalMatchingSize_bounds hω ht_le_n
    have hb1R : (matchingCount ω t : ℝ) ≤ (finalMatchingSize ω : ℝ) := by exact_mod_cast hb1
    have hb2R : 2 * (finalMatchingSize ω : ℝ) ≤
        2 * (matchingCount ω t : ℝ) + (vertCount ω t : ℝ) := by
      exact_mod_cast hb2
    have hV_div : (vertCount ω t : ℝ) / n < η / 3 + η / 3 := by
      have h1 := (abs_lt.mp hV_err).2
      have h2 : (vertCount ω t : ℝ) / n < modGreedyN c κ ((t : ℝ) / n) +
          C * (n : ℝ) ^ (-(1 : ℝ) / 10) := by
        rw [← hpow_div, div_lt_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']; linarith
      linarith
    have hm_div : (matchingCount ω t : ℝ) / n = 1 - (t : ℝ) / n - (vertCount ω t : ℝ) / n := by
      field_simp [hn_pos.ne']; linarith
    have ht_div_le : (t : ℝ) / n ≤ σ := (div_le_iff₀ hn_pos).mpr ht_le_σn
    have ht_div_gt : σ - 1 / n < (t : ℝ) / n := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_pos]; linarith
    have h1n_lt : 1 / (n : ℝ) < η / 3 := by
      have := (div_lt_iff₀ hη).mp hnη; rw [div_lt_iff₀ hn_pos]; linarith
    have hlow : (1 - τ₀) - η < (finalMatchingSize ω : ℝ) / n := by
      have hge := div_le_div_of_nonneg_right hb1R hn_pos.le; linarith
    have hhigh : (finalMatchingSize ω : ℝ) / n < (1 - τ₀) + η := by
      have hle : (finalMatchingSize ω : ℝ) / n ≤ 1 - (t : ℝ) / n := by
        have h1 : (finalMatchingSize ω : ℝ) ≤ (matchingCount ω t : ℝ) + (vertCount ω t : ℝ) / 2 :=
          by linarith
        have h2 : (finalMatchingSize ω : ℝ) / n ≤
            (matchingCount ω t : ℝ) / n + (vertCount ω t : ℝ) / (2 * n) := by
          rw [show (matchingCount ω t : ℝ) / n + (vertCount ω t : ℝ) / (2 * n) =
              ((matchingCount ω t : ℝ) + (vertCount ω t : ℝ) / 2) / n by ring]
          exact div_le_div_of_nonneg_right h1 hn_pos.le
        have hhalf : (vertCount ω t : ℝ) / n = 2 * ((vertCount ω t : ℝ) / (2 * n)) := by ring
        have hnn : 0 ≤ (vertCount ω t : ℝ) / (2 * n) := by positivity
        linarith
      linarith
    change |(finalMatchingSize ω : ℝ) / (n : ℝ) - (1 - τ₀)| < η
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hTraj tendsto_const_nhds
    (hev_le.mono fun _ h ↦ h.1) (hev_le.mono fun _ h ↦ h.2)

/-- Multiplicative `μ ~ (1 - modGreedyTau0 c κ) * n` form of MODIFIED GREEDY concentration. -/
theorem modGreedy_finalMatchingSize_ratio_whp {c κ η : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hη : 0 < η) :
    Filter.Tendsto
      (fun n ↦ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) / ((1 - modGreedyTau0 c κ) * (n : ℝ)) - 1| < η})
      Filter.atTop (nhds 1) := by
  set α : ℝ := 1 - modGreedyTau0 c κ
  have hα : 0 < α := sub_pos.mpr (modGreedyTau0_mem hc hκ).2
  refine (modGreedy_finalMatchingSize_whp hc hκ (mul_pos hη hα)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have heq : (finalMatchingSize ω : ℝ) / (α * (n : ℝ)) - 1 =
      ((finalMatchingSize ω : ℝ) / (n : ℝ) - α) / α := by field_simp [hα.ne', hn_pos.ne']
  rw [heq, abs_div, abs_of_pos hα, div_lt_iff₀ hα]

end Papers.arxiv_2307_00657
