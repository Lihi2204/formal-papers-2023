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

public import Papers.arxiv_2301_05386.Appendix
public import Papers.arxiv_2301_05386.Foundations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dense-Regime Analytic Estimates, Collision Counting, and Product-Bernoulli Sampling

Shared analytic, combinatorial, and product-Bernoulli tuple-sampling infrastructure for the dense
and sublinear domination threshold regimes of Ghurumuruhan Ganesan, *Robust Domination in Random
Graphs* (`arXiv:2301.05386`):

1. **Analytic and logarithmic growth estimates**: `exp_one_le_four`, `log_two_lt_three_fourths`,
   `neg_log_one_sub_le_three_halves_mul`, `exists_nat_log_sq_le_mul`, `exists_nat_log_le_mul`,
   `exists_nat_const_le_rpow`, and `uFun_ge_of_le_one_sub_exp`.
2. **Closed-neighborhood cardinality and collision counting**:
   `card_sdiff_closedNeighborFinset_ge`, `card_closedNeighborFinset_sdiff_ge`, `collisionCount`,
   `injective_of_collisionCount_eq_zero`, and `card_filter_le_card_image_add_collisionCount`.
3. **Uniform tuple sampling and product-Bernoulli domination**: `exists_injective_tuple_prod_le`,
   `edgeProdMeasure`, `notDomBlock`, `notDomEvent`, `notDomInd`, `notDomInd_mem_Icc`,
   `iIndepFun_notDomInd`, `integral_notDomInd`,
   `binomialRandom_real_dominationNumber_ge_of_notDomInd`, and
   `binomialRandom_real_dominationNumber_le_of_tuple_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real Set SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Elementary analytic and logarithmic growth estimates -/

section AnalyticEstimates

/-- Elementary upper bound `exp 1 ≤ 4`. -/
theorem exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := inv_anti₀ (by norm_num) h1
    rw [inv_inv] at this; norm_num at this; exact this
  calc Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2 ^ 2 := pow_le_pow_left₀ (Real.exp_nonneg _) h2 2
    _ = 4 := by norm_num

/-- Elementary upper bound `log 2 < 3 / 4`. -/
theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  have hexp3 : (16 : ℝ) < Real.exp 3 := by
    have hsixth : (1 + (1 / 6 : ℝ)) ^ 6 ≤ Real.exp 1 := by
      calc (1 + (1 / 6 : ℝ)) ^ 6 ≤ (Real.exp (1 / 6 : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]) 6
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hcube : (1 + (1 / 6 : ℝ)) ^ 18 ≤ Real.exp 3 := by
      calc (1 + (1 / 6 : ℝ)) ^ 18 = ((1 + (1 / 6 : ℝ)) ^ 6) ^ 3 := by ring
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hsixth 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h16 : (16 : ℝ) < (1 + (1 / 6 : ℝ)) ^ 18 := by norm_num
    exact lt_of_lt_of_le h16 hcube
  have hlog : Real.log ((2 : ℝ) ^ 4) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]; linarith
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- On `[0, 1 / 2]`, `-log (1 - p)` is bounded above by `(3 / 2) * p`. -/
theorem neg_log_one_sub_le_three_halves_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    -Real.log (1 - p) ≤ (3 / 2) * p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp
  rcases hp1.eq_or_lt with rfl | hp_lt
  · rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith [log_two_lt_three_fourths]
  let f : ℝ → ℝ := fun t ↦ (2 * Real.log 2) * t + Real.log (1 - t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (2 * Real.log 2 - 1 / (1 - t)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    convert ((hasDerivAt_id' t).const_mul (2 * Real.log 2)).add (hsub.log h1t.ne') using 1
    ring
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hfhalf : f (1 / 2) = 0 := by
    dsimp only [f]; rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, Real.log_inv]; ring
  have hfp : 0 ≤ f p := by
    by_contra hlt; push Not at hlt
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f
      (fun t ↦ 2 * Real.log 2 - 1 / (1 - t)) hp_pos (hf_cont.mono (Set.Icc_subset_Icc_right hp1))
      (fun t ht ↦ hf_deriv t ⟨ht.1.le, ht.2.le.trans hp1⟩)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f
      (fun t ↦ 2 * Real.log 2 - 1 / (1 - t)) hp_lt (hf_cont.mono (Set.Icc_subset_Icc_left hp0))
      (fun t ht ↦ hf_deriv t ⟨hp0.trans ht.1.le, ht.2.le⟩)
    rw [hf0, sub_zero, sub_zero] at hslope₁; rw [hfhalf, zero_sub] at hslope₂
    have hneg1 : 2 * Real.log 2 - 1 / (1 - c₁) < 0 := by
      rw [hslope₁]; exact div_neg_of_neg_of_pos hlt hp_pos
    have hpos2 : 0 < 2 * Real.log 2 - 1 / (1 - c₂) := by
      rw [hslope₂]; exact div_pos (by linarith) (sub_pos.mpr hp_lt)
    have hdiv_lt : 1 / (1 - c₁) < 1 / (1 - c₂) :=
      div_lt_div_of_pos_left zero_lt_one (by linarith [hc₂.2]) (by linarith [hc₁.2.trans hc₂.1])
    linarith
  dsimp only [f] at hfp
  have hmul : (2 * Real.log 2) * p ≤ (3 / 2) * p :=
    mul_le_mul_of_nonneg_right (by linarith [log_two_lt_three_fourths]) hp0
  linarith

/-- For every `c > 0`, `(Real.log n) ^ 2 ≤ c * n` for all sufficiently large `n : ℕ`. -/
theorem exists_nat_log_sq_le_mul {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (Real.log (n : ℝ)) ^ 2 ≤ c * (n : ℝ) := by
  refine ⟨⌈(16 / c) ^ 2⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hceil : (16 / c) ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(16 / c) ^ 2⌉₊ ≤ n by omega))
  have hsqrt : 16 / c ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 16 / c)]; exact Real.sqrt_le_sqrt hceil
  have hmul : 16 * Real.sqrt (n : ℝ) ≤ c * (n : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hsqrt) (Real.sqrt_nonneg (n : ℝ))
    calc 16 * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) * 16 := by ring
      _ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * c) := h2
      _ = c * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = c * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
  set y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy4 : y ^ 4 = (n : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hy2 : y ^ 2 = Real.sqrt (n : ℝ) := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
  have hlog_y : Real.log (n : ℝ) = 4 * Real.log y := by rw [← hy4, Real.log_pow]; ring
  have hlog_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  calc (Real.log (n : ℝ)) ^ 2 = (4 * Real.log y) ^ 2 := by rw [hlog_y]
    _ ≤ (4 * y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = 16 * Real.sqrt (n : ℝ) := by rw [← hy2]; ring
    _ ≤ c * (n : ℝ) := hmul

/-- For every `c > 0`, `Real.log n ≤ c * n` for all sufficiently large `n : ℕ`. -/
theorem exists_nat_log_le_mul {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Real.log (n : ℝ) ≤ c * (n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_log_sq_le_mul (c := c ^ 2) (sq_pos_of_pos hc)
  refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ (c * (n : ℝ)) ^ 2 := by
    calc (Real.log (n : ℝ)) ^ 2 ≤ c ^ 2 * (n : ℝ) := hN₀ n (le_trans (le_max_right _ _) hn)
      _ ≤ c ^ 2 * (n : ℝ) * (n : ℝ) := le_mul_of_one_le_right (by positivity)
          (by exact_mod_cast (by omega : 1 ≤ n))
      _ = (c * (n : ℝ)) ^ 2 := by ring
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hcn_nn : 0 ≤ c * (n : ℝ) := mul_nonneg hc.le hn_pos.le
  nlinarith

/-- For every `a > 0` and `c > 0`, `a ≤ (n : ℝ) ^ c` for all sufficiently large `n : ℕ`. -/
theorem exists_nat_const_le_rpow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → a ≤ (n : ℝ) ^ c := by
  refine ⟨⌈Real.exp (Real.log a / c)⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hceil : Real.exp (Real.log a / c) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.log a / c)⌉₊ ≤ n by omega))
  have hlog : Real.log a / c ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.log a / c)]; exact Real.log_le_log (Real.exp_pos _) hceil
  calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
    _ ≤ Real.exp (Real.log (n : ℝ) * c) := Real.exp_le_exp.mpr ((div_le_iff₀ hc).mp hlog)
    _ = (n : ℝ) ^ c := (Real.rpow_def_of_pos hn_pos c).symm

/-- Lower bound on the diagonal threshold scale `uFun n p p` when
`6 / n ≤ p ≤ 1 - exp (-α ^ 2 * (1 - r₀) / 16)`. -/
theorem uFun_ge_of_le_one_sub_exp {α r₀ : ℝ} (hα : 0 < α) (hr₀1 : r₀ < 1) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (p : unitInterval),
      N₀ ≤ n → 6 / (n : ℝ) ≤ (p : ℝ) →
      (p : ℝ) ≤ 1 - Real.exp (-α ^ 2 * (1 - r₀) / 16) →
      8 / (α ^ 2 * (1 - r₀)) * Real.log (n : ℝ) ≤ uFun n p p := by
  let p_up : ℝ := 1 - Real.exp (-α ^ 2 * (1 - r₀) / 16)
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  have hα_pos : 0 < α ^ 2 * (1 - r₀) / 16 := by positivity
  have hp_up_pos : 0 < p_up := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp_up_lt1 : p_up < 1 := by
    dsimp only [p_up]; linarith [Real.exp_pos (-α ^ 2 * (1 - r₀) / 16)]
  let B : ℝ := max 4 (max (7 / p_up) (p_up⁻¹ ^ 2))
  refine ⟨⌈B⌉₊ + 1, fun n p hn hlp hpu ↦ ?_⟩
  have hnB : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (show ⌈B⌉₊ ≤ n by omega))
  have hn4 : 4 ≤ n := by exact_mod_cast ((le_max_left _ _).trans hnB : (4 : ℝ) ≤ (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h5_lt_p : 5 / (n : ℝ) < (p : ℝ) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) hn_pos) hlp
  have hanti : uFun n p_up p_up ≤ uFun n p p :=
    uFun_diag_antitone hn4 (by linarith [exp_one_le_four]) h5_lt_p hpu hp_up_lt1
  have habs_pup : |Real.log (1 - p_up)| = α ^ 2 * (1 - r₀) / 16 := by
    have h1 : 1 - p_up = Real.exp (-α ^ 2 * (1 - r₀) / 16) := by dsimp only [p_up]; ring
    rw [h1, Real.log_exp, abs_of_neg (by linarith)]; ring
  have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) * p_up) := by
    have hinv_le : p_up⁻¹ ^ 2 ≤ (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hnB
    have hlog_inv : 2 * Real.log (p_up⁻¹) ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) hinv_le
      rw [Real.log_pow] at h; push_cast at h; exact h
    rw [Real.log_mul hn_pos.ne' hp_up_pos.ne', Real.log_inv] at *; linarith
  have hu_pup : 8 / (α ^ 2 * (1 - r₀)) * Real.log (n : ℝ) ≤ uFun n p_up p_up := by
    rw [uFun_def, habs_pup]
    have hdiv : (Real.log (n : ℝ) / 2) / (α ^ 2 * (1 - r₀) / 16) ≤
        Real.log ((n : ℝ) * p_up) / (α ^ 2 * (1 - r₀) / 16) :=
      div_le_div_of_nonneg_right hlog_half hα_pos.le
    have halg : (Real.log (n : ℝ) / 2) / (α ^ 2 * (1 - r₀) / 16) =
        8 / (α ^ 2 * (1 - r₀)) * Real.log (n : ℝ) := by field_simp [hα.ne', h1r₀.ne']; ring
    linarith
  exact hu_pup.trans hanti

end AnalyticEstimates

/-! ### 2. Closed-neighborhood bounds, collision counting, and tuple selection -/

section CombinatorialSampling

/-- When `H` has maximum degree at most `r₀ * n - 1`, at least `(1 - r₀) * n` vertices lie outside
the closed neighborhood of `v`. -/
theorem card_sdiff_closedNeighborFinset_ge {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {r₀ : ℝ}
    (hΔ : (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1) (v : Fin n) :
    (1 - r₀) * (n : ℝ) ≤ ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) := by
  have hcard_nb : ((H.closedNeighborFinset v).card : ℝ) ≤ r₀ * (n : ℝ) := by
    have h1 : (H.closedNeighborFinset v).card ≤ H.degree v + 1 := by
      rw [H.closedNeighborFinset_def]
      exact (Finset.card_insert_le _ _).trans (by simp [H.card_neighborFinset_eq_degree])
    have h3 : ((H.closedNeighborFinset v).card : ℝ) ≤ (H.maxDegree : ℝ) + 1 := by
      exact_mod_cast (h1.trans (Nat.add_le_add_right (H.degree_le_maxDegree v) 1))
    linarith
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H.closedNeighborFinset v))
  rw [Finset.card_univ, Fintype.card_fin] at hsub
  have hcast : ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) +
      ((H.closedNeighborFinset v).card : ℝ) = (n : ℝ) := by exact_mod_cast hsub
  linarith

/-- If every vertex in `G` has degree at least `n * p * (1 - ε)` and `H` has maximum degree at
most `r₀ * n - 1`, then every vertex `y` has at least `(p * (1 - ε) - r₀) * n` closed neighbors
in `G \ H`. -/
theorem card_closedNeighborFinset_sdiff_ge {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] {p : unitInterval} {ε r₀ : ℝ}
    (hdeg : ∀ y : Fin n, (n : ℝ) * (p : ℝ) * (1 - ε) ≤ (G.degree y : ℝ))
    (hΔ : (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1) (y : Fin n) :
    ((p : ℝ) * (1 - ε) - r₀) * (n : ℝ) ≤ (((G \ H).closedNeighborFinset y).card : ℝ) := by
  classical
  have hsub : G.neighborFinset y \ H.neighborFinset y ⊆ (G \ H).closedNeighborFinset y := by
    intro w hw
    obtain ⟨hwG, hwH⟩ := Finset.mem_sdiff.mp hw
    rw [SimpleGraph.mem_closedNeighborFinset, sdiff_adj]
    exact Or.inr ⟨(G.mem_neighborFinset y w).mp hwG, fun h ↦ hwH ((H.mem_neighborFinset y w).mpr h)⟩
  have hcard1 : G.degree y ≤ (G.neighborFinset y \ H.neighborFinset y).card + H.degree y := by
    rw [← G.card_neighborFinset_eq_degree y, ← H.card_neighborFinset_eq_degree y]
    exact Finset.card_le_card_sdiff_add_card
  have hcard2 :
      (G.degree y : ℝ) ≤ (((G \ H).closedNeighborFinset y).card : ℝ) + (H.maxDegree : ℝ) := by
    exact_mod_cast
      hcard1.trans (Nat.add_le_add (Finset.card_le_card hsub) (H.degree_le_maxDegree y))
  have hy := hdeg y
  linarith

/-- Number of strictly ordered colliding index pairs `(i, j)` with `i < j` and `x i = x j`. -/
def collisionCount {t n : ℕ} (x : Fin t → Fin n) : ℕ :=
  (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2 ∧ x q.1 = x q.2).card

/-- Definitional unfolding of `collisionCount`. -/
theorem collisionCount_def {t n : ℕ} (x : Fin t → Fin n) :
    collisionCount x =
      (Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2 ∧ x q.1 = x q.2).card :=
  rfl

/-- A tuple `x : Fin t → Fin n` with `collisionCount x = 0` is injective. -/
theorem injective_of_collisionCount_eq_zero {t n : ℕ} {x : Fin t → Fin n}
    (h : collisionCount x = 0) : Function.Injective x := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hpos : 0 < collisionCount x := Finset.card_pos.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hij⟩⟩
    omega
  · rfl
  · have hpos : 0 < collisionCount x := Finset.card_pos.mpr ⟨(j, i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hij.symm⟩⟩
    omega

private lemma card_le_one_add_card_lt_pairs {t : ℕ} (S : Finset (Fin t)) :
    S.card ≤ 1 + ((S ×ˢ S).filter fun q : Fin t × Fin t ↦ q.1 < q.2).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    rcases S.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hsub : ((S ×ˢ S).filter fun q : Fin t × Fin t ↦ q.1 < q.2) ⊆
          (((insert a S) ×ˢ (insert a S)).filter fun q : Fin t × Fin t ↦ q.1 < q.2) :=
        Finset.filter_subset_filter _
          (Finset.product_subset_product (Finset.subset_insert a S) (Finset.subset_insert a S))
      have hex : ∃ q ∈ ((insert a S) ×ˢ (insert a S)).filter fun q : Fin t × Fin t ↦ q.1 < q.2,
          q ∉ (S ×ˢ S).filter fun q : Fin t × Fin t ↦ q.1 < q.2 := by
        rcases lt_trichotomy a b with hab | rfl | hba
        · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_insert_self a S, Finset.mem_insert_of_mem hb⟩, hab⟩, fun h ↦ ha ?_⟩
          exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
        · exact absurd hb ha
        · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_insert_of_mem hb, Finset.mem_insert_self a S⟩, hba⟩, fun h ↦ ha ?_⟩
          exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
      obtain ⟨q, hq1, hq2⟩ := hex
      have hlt := Finset.card_lt_card ⟨hsub, fun h ↦ hq2 (h hq1)⟩
      omega

/-- The number of indices `i` with `x i ∈ S` is at most `|(Finset.univ.image x ∩ S)|` plus
`collisionCount x`. -/
theorem card_filter_le_card_image_add_collisionCount {t n : ℕ} (x : Fin t → Fin n)
    (S : Finset (Fin n)) :
    (Finset.univ.filter fun i : Fin t ↦ x i ∈ S).card ≤
      (Finset.univ.image x ∩ S).card + collisionCount x := by
  let T : Finset (Fin n) := Finset.univ.image x ∩ S
  let fib (u : Fin n) : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ x i = u
  have hpart : (Finset.univ.filter fun i : Fin t ↦ x i ∈ S).card = ∑ u ∈ T, (fib u).card := by
    have hbi : Finset.univ.filter (fun i : Fin t ↦ x i ∈ S) = T.biUnion fib := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, T, fib,
        Finset.mem_inter, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨x i, ⟨⟨i, rfl⟩, hi⟩, rfl⟩, fun ⟨_, ⟨_, huS⟩, hxu⟩ ↦ hxu ▸ huS⟩
    rw [hbi, Finset.card_biUnion]
    exact fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
  let pairs (u : Fin n) : Finset (Fin t × Fin t) :=
    (fib u ×ˢ fib u).filter fun q : Fin t × Fin t ↦ q.1 < q.2
  have hpairs_sum : ∑ u ∈ T, (pairs u).card ≤ collisionCount x := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun q hq ↦ ?_
      obtain ⟨u, _, hqu⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hqu
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
        (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm⟩
    · intro u₁ _ u₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq₂).1).1).2
      exact hne (h1.symm.trans h2)
  calc (Finset.univ.filter fun i : Fin t ↦ x i ∈ S).card
      = ∑ u ∈ T, (fib u).card := hpart
    _ ≤ ∑ u ∈ T, (1 + (pairs u).card) := Finset.sum_le_sum fun u _ ↦
          card_le_one_add_card_lt_pairs (fib u)
    _ = T.card + ∑ u ∈ T, (pairs u).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ T.card + collisionCount x := Nat.add_le_add_left hpairs_sum _

private noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ProbabilityTheory.uniformOn Set.univ

private lemma isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformFinMeasure n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hn⟩, Set.mem_univ _⟩

private lemma uniformFinMeasure_real_setOf {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Prop)
    [DecidablePred P] :
    (uniformFinMeasure n).real {u : Fin n | P u} =
      ((Finset.univ.filter P).card : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  have hfinU : (Set.univ : Set (Fin n)).Finite := Set.finite_univ
  have hfinP : {u : Fin n | P u}.Finite := Set.toFinite _
  have hinter : #(hfinU.toFinset ∩ hfinP.toFinset) = (Finset.univ.filter P).card := by
    congr 1; ext u; simp
  have hcardU : #hfinU.toFinset = n := by
    rw [← Set.ncard_eq_toFinset_card Set.univ hfinU, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [measureReal_def, uniformFinMeasure]
  conv_lhs => rw [← Set.Finite.coe_toFinset hfinU, ← Set.Finite.coe_toFinset hfinP]
  rw [ProbabilityTheory.uniformOn_apply_finset, hinter, hcardU, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma integral_uniformFinMeasure {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∫ u, f u ∂(uniformFinMeasure n) = (∑ u : Fin n, f u) / (n : ℝ) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  rw [integral_fintype (f := f) Integrable.of_finite]
  have hsing : ∀ u : Fin n, (uniformFinMeasure n).real {u} = 1 / (n : ℝ) := fun u ↦ by
    have heq : ({u} : Set (Fin n)) = {w : Fin n | w = u} := by ext; simp
    rw [heq, uniformFinMeasure_real_setOf hn]; simp [Finset.filter_eq']
  simp_rw [smul_eq_mul, hsing, one_div, inv_mul_eq_div, ← Finset.sum_div]

private lemma integral_collisionCount_pi_uniformFinMeasure {t n : ℕ} (hn : 1 ≤ n) :
    ∫ x : Fin t → Fin n, (collisionCount x : ℝ)
        ∂(Measure.pi fun _ : Fin t ↦ uniformFinMeasure n) ≤
      (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  set μX := Measure.pi fun _ : Fin t ↦ uniformFinMeasure n
  let Q : Finset (Fin t × Fin t) := Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2
  have hcast : ∀ x : Fin t → Fin n, (collisionCount x : ℝ) =
      ∑ q ∈ Q, ({y : Fin t → Fin n | y q.1 = y q.2}).indicator (1 : (Fin t → Fin n) → ℝ) x := by
    intro x
    simp only [collisionCount, Q, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hlt : q.1 < q.2 <;> by_cases heq : x q.1 = x q.2 <;> simp [hlt, heq]
  simp_rw [hcast]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ q ∈ Q,
      (∫ x : Fin t → Fin n,
          ({y : Fin t → Fin n | y q.1 = y q.2}).indicator (1 : (Fin t → Fin n) → ℝ) x ∂μX) =
        1 / (n : ℝ) := by
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2.ne
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    have hpart : {y : Fin t → Fin n | y q.1 = y q.2} =
        ⋃ u ∈ (Finset.univ : Finset (Fin n)),
          Set.univ.pi (fun i : Fin t ↦ if i = q.1 ∨ i = q.2 then {u} else Set.univ) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
        Set.mem_univ_pi]
      refine ⟨fun h ↦ ⟨y q.1, fun i ↦ ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      · split_ifs with hi
        · rcases hi with rfl | rfl
          · exact Set.mem_singleton _
          · exact Set.mem_singleton_iff.mpr h.symm
        · exact Set.mem_univ _
      · have h1 := hu q.1; have h2 := hu q.2
        simp only [true_or, or_true, ↓reduceIte, Set.mem_singleton_iff] at h1 h2
        exact h1.trans h2.symm
    have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun u ↦ Set.univ.pi (fun i : Fin t ↦ if i = q.1 ∨ i = q.2 then {u} else Set.univ)) :=
      fun u₁ _ u₂ _ hu ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        have h1 := Set.mem_univ_pi.mp hy₁ q.1; have h2 := Set.mem_univ_pi.mp hy₂ q.1
        simp only [true_or, ↓reduceIte, Set.mem_singleton_iff] at h1 h2
        exact hu (h1.symm.trans h2)
    rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    have hfiber : ∀ u : Fin n,
        μX.real (Set.univ.pi (fun i : Fin t ↦ if i = q.1 ∨ i = q.2 then {u} else Set.univ)) =
          (1 / (n : ℝ)) ^ 2 := fun u ↦ by
      dsimp only [μX]
      rw [measureReal_def, Measure.pi_pi]
      have hsing : (uniformFinMeasure n) {u} = ENNReal.ofReal (1 / (n : ℝ)) := by
        have h1 : ((uniformFinMeasure n) {u}).toReal = 1 / (n : ℝ) := by
          rw [← measureReal_def]
          have heq : ({u} : Set (Fin n)) = {w : Fin n | w = u} := by ext; simp
          rw [heq, uniformFinMeasure_real_setOf hn]; simp [Finset.filter_eq']
        rw [← h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hprod_eq : (∏ i : Fin t,
          (uniformFinMeasure n) (if i = q.1 ∨ i = q.2 then {u} else Set.univ)) =
          (uniformFinMeasure n) {u} * (uniformFinMeasure n) {u} := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin t ↦ i = q.1 ∨ i = q.2)]
        have h1 : (Finset.univ.filter fun i : Fin t ↦ i = q.1 ∨ i = q.2) = {q.1, q.2} := by
          ext i; simp
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ (i = q.1 ∨ i = q.2)),
            (uniformFinMeasure n) (if i = q.1 ∨ i = q.2 then {u} else Set.univ) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Finset.mem_filter.mp hi).2), measure_univ]
        rw [h1, Finset.prod_pair hne, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), h2, mul_one]
      rw [hprod_eq, hsing, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), sq]
    rw [Finset.sum_congr rfl fun u _ ↦ hfiber u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp [hn_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hQ_card : (Q.card : ℝ) ≤ (t : ℝ) ^ 2 / 2 := by
    have hnat : 2 * Q.card + t = t ^ 2 := by
      let P_eq := (Finset.univ : Finset (Fin t × Fin t)).filter fun q ↦ q.1 = q.2
      let P_gt := (Finset.univ : Finset (Fin t × Fin t)).filter fun q ↦ q.2 < q.1
      have huniv : (Finset.univ : Finset (Fin t × Fin t)) = P_eq ∪ (Q ∪ P_gt) := by
        ext q
        simp only [P_eq, Q, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_trichotomy q.1 q.2 with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
      have hd1 : Disjoint P_eq (Q ∪ P_gt) := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        have heq := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_union.mp h2 with h | h
        · exact absurd (Finset.mem_filter.mp h).2 (heq ▸ lt_irrefl _)
        · exact absurd (Finset.mem_filter.mp h).2 (heq ▸ lt_irrefl _)
      have hd2 : Disjoint Q P_gt := Finset.disjoint_left.mpr fun q h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hceq : P_eq.card = t :=
        (Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun q₁ h1 q₂ h2 h ↦ Prod.ext h (by
            rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2, h]))
          (fun a _ ↦ ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans
          (by simp)
      have hcgt : P_gt.card = Q.card := Finset.card_bij (fun q _ ↦ (q.2, q.1))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ _ _ h ↦ by injection h with h2 h1; exact Prod.ext h1 h2)
        (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      have hc := congrArg Finset.card huniv
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2, hceq, hcgt] at hc
      rw [sq]; omega
    have hcast_q : 2 * (Q.card : ℝ) + (t : ℝ) = (t : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc (Q.card : ℝ) * (1 / (n : ℝ)) ≤ ((t : ℝ) ^ 2 / 2) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hQ_card (by positivity)
    _ = (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by ring

/-- When `t ^ 2 ≤ (1 / 2) * n` and each row average `(∑ u, f v u / n) ^ t ≤ B`, Markov's inequality
yields an injective `t`-tuple `x : Fin t → Fin n` (`collisionCount x = 0`) satisfying
`∑ v, ∏ i, f v (x i) ≤ 4 * n * B`. -/
theorem exists_injective_tuple_prod_le {t n : ℕ} (hn1 : 1 ≤ n)
    (ht_sq : (t : ℝ) ^ 2 ≤ (1 / 2) * (n : ℝ)) (f : Fin n → Fin n → ℝ)
    (hf0 : ∀ v u, 0 ≤ f v u) {B : ℝ} (hB_pos : 0 < B)
    (hf_avg : ∀ v : Fin n, ((∑ u : Fin n, f v u) / (n : ℝ)) ^ t ≤ B) :
    ∃ x : Fin t → Fin n, collisionCount x = 0 ∧
      ∑ v : Fin n, ∏ i : Fin t, f v (x i) ≤ 4 * (n : ℝ) * B := by
  set μX := Measure.pi fun _ : Fin t ↦ uniformFinMeasure n
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn1
  let Z (x : Fin t → Fin n) : ℝ := ∑ v : Fin n, ∏ i : Fin t, f v (x i)
  have hZ_nn : ∀ x : Fin t → Fin n, 0 ≤ Z x := fun x ↦
    Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun i _ ↦ hf0 v (x i)
  have hZ_int : ∫ x : Fin t → Fin n, Z x ∂μX ≤ (n : ℝ) * B := by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ v : Fin n, ∫ x : Fin t → Fin n, (∏ i : Fin t, f v (x i)) ∂μX ≤ B := fun v ↦ by
      have hprod_int : ∫ x : Fin t → Fin n, (∏ i : Fin t, f v (x i)) ∂μX =
          (∫ u, f v u ∂(uniformFinMeasure n)) ^ t := by
        simpa [μX, Fintype.card_fin] using
          (MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin t) (f v)
            (μ := uniformFinMeasure n))
      rw [hprod_int, integral_uniformFinMeasure hn1]; exact hf_avg v
    calc ∑ v : Fin n, ∫ x : Fin t → Fin n, (∏ i : Fin t, f v (x i)) ∂μX
        ≤ ∑ _v : Fin n, B := Finset.sum_le_sum fun v _ ↦ hterm v
      _ = (n : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let B_Z : ℝ := 4 * (n : ℝ) * B
  have hBZ_pos : 0 < B_Z := by positivity
  let E_R : Set (Fin t → Fin n) := {x : Fin t → Fin n | 1 ≤ (collisionCount x : ℝ)}
  let E_Z : Set (Fin t → Fin n) := {x : Fin t → Fin n | B_Z < Z x}
  have hER_le : μX.real E_R ≤ 1 / 4 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μX)
      (Filter.Eventually.of_forall fun x : Fin t → Fin n ↦ Nat.cast_nonneg (collisionCount x))
      Integrable.of_finite (ε := 1)
    have hint := integral_collisionCount_pi_uniformFinMeasure (t := t) hn1
    have h1 : (t : ℝ) ^ 2 / (2 * (n : ℝ)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hEZ_le : μX.real E_Z ≤ 1 / 4 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μX)
      (Filter.Eventually.of_forall hZ_nn) Integrable.of_finite (ε := B_Z)
    have hsub : E_Z ⊆ {x : Fin t → Fin n | B_Z ≤ Z x} :=
      fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)
    have h1 : B_Z * μX.real E_Z ≤ (1 / 4) * B_Z := by
      calc B_Z * μX.real E_Z ≤ B_Z * μX.real {x | B_Z ≤ Z x} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hBZ_pos.le
        _ ≤ ∫ x, Z x ∂μX := hmk
        _ ≤ (1 / 4) * B_Z := by dsimp only [B_Z]; linarith [hZ_int]
    nlinarith
  have hunion_lt : μX.real (E_R ∪ E_Z) < 1 := by
    calc μX.real (E_R ∪ E_Z) ≤ μX.real E_R + μX.real E_Z := measureReal_union_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hER_le hEZ_le
      _ < 1 := by norm_num
  have hne : (E_R ∪ E_Z)ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, probReal_univ] at hunion_lt; linarith
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx
  refine ⟨x, ?_, ?_⟩
  · by_contra hne0
    exact hx.1
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0 : (1 : ℝ) ≤ (collisionCount x : ℝ))
  · by_contra hgt; push Not at hgt; exact hx.2 hgt

/-! ### 3. Product-Bernoulli edge space and non-domination indicators -/

/-- Independent `Bernoulli(p)` product measure on the unordered off-diagonal edge indicators of
`Fin n`. -/
noncomputable def edgeProdMeasure (n : ℕ) (p : unitInterval) :
    Measure ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
  Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p

/-- Definitional unfolding of `edgeProdMeasure`. -/
theorem edgeProdMeasure_def (n : ℕ) (p : unitInterval) :
    edgeProdMeasure n p = Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p :=
  rfl

/-- `edgeProdMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureEdgeProdMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (edgeProdMeasure n p) := by
  rw [edgeProdMeasure_def]; infer_instance

/-- Off-diagonal unordered edges joining `v ∉ D` to `D \ H.closedNeighborFinset v`. -/
noncomputable def notDomBlock {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  if hv : v ∈ Finset.univ \ D then
    (D \ H.closedNeighborFinset v).attach.image fun u ↦
      ⟨s(u.1, v), by
        rw [Sym2.mk_isDiag_iff]
        exact fun huv ↦ (Finset.mem_sdiff.mp hv).2 (huv ▸ (Finset.mem_sdiff.mp u.2).1)⟩
  else ∅

/-- Definitional unfolding of `notDomBlock`. -/
theorem notDomBlock_def {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) :
    notDomBlock H D v =
      if hv : v ∈ Finset.univ \ D then
        (D \ H.closedNeighborFinset v).attach.image fun u ↦
          ⟨s(u.1, v), by
            rw [Sym2.mk_isDiag_iff]
            exact fun huv ↦ (Finset.mem_sdiff.mp hv).2 (huv ▸ (Finset.mem_sdiff.mp u.2).1)⟩
      else ∅ :=
  rfl

private lemma card_notDomBlock {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) {v : Fin n} (hv : v ∈ Finset.univ \ D) :
    (notDomBlock H D v).card = (D \ H.closedNeighborFinset v).card := by
  rw [notDomBlock_def, dite_eq_left hv, Finset.card_image_of_injective, Finset.card_attach]
  intro u₁ u₂ h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Subtype.ext h1
  · exact absurd (h1 ▸ (Finset.mem_sdiff.mp u₁.2).1) (Finset.mem_sdiff.mp hv).2

private lemma pairwiseDisjoint_notDomBlock {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (notDomBlock H D) := by
  intro v₁ _ v₂ _ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  by_cases hv₁ : v₁ ∈ Finset.univ \ D <;> by_cases hv₂ : v₂ ∈ Finset.univ \ D <;>
    simp only [notDomBlock_def, dite_eq_left, dite_eq_right, hv₁, hv₂, not_false_eq_true,
      Finset.notMem_empty] at he₁ he₂
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp he₁
  obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp he₂
  rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hne h2.symm
  · exact (Finset.mem_sdiff.mp hv₁).2 (h1 ▸ (Finset.mem_sdiff.mp u₂.2).1)

/-- Cylinder event in the product-Bernoulli edge space where vertex `v ∉ D` receives no edge from
`D \ H.closedNeighborFinset v`. -/
noncomputable def notDomEvent {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) : Set ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
  Set.univ.pi fun e ↦ if e ∈ notDomBlock H D v then {false} else Set.univ

/-- Definitional unfolding of `notDomEvent`. -/
theorem notDomEvent_def {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) :
    notDomEvent H D v =
      Set.univ.pi fun e ↦ if e ∈ notDomBlock H D v then {false} else Set.univ :=
  rfl

private lemma measurableSet_notDomEvent {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) : MeasurableSet (notDomEvent H D v) := by
  rw [notDomEvent_def]
  exact MeasurableSet.univ_pi fun _ ↦ (Set.toFinite _).measurableSet

/-- Indicator random variable of `notDomEvent H D v` on the product-Bernoulli edge space. -/
noncomputable def notDomInd {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) : ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) → ℝ :=
  (notDomEvent H D v).indicator (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `notDomInd`. -/
theorem notDomInd_def {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) :
    notDomInd H D v = (notDomEvent H D v).indicator (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- `notDomInd H D v ω` takes values in `[0, 1]`. -/
theorem notDomInd_mem_Icc {n : ℕ} (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) (v : Fin n) (ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :
    notDomInd H D v ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [notDomInd_def]
  by_cases hω : ω ∈ notDomEvent H D v <;> simp [hω]

/-- Mutual independence of the non-domination indicators `notDomInd H D v` across `v : Fin n`
under `edgeProdMeasure n p`. -/
theorem iIndepFun_notDomInd {n : ℕ} (p : unitInterval) (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) :
    iIndepFun (notDomInd H D) (edgeProdMeasure n p) := by
  refine iIndepSet.iIndepFun_indicator ?_
  rw [ProbabilityTheory.iIndepSet_iff_meas_biInter (measurableSet_notDomEvent H D)]
  intro S
  have hinter : (⋂ v ∈ S, notDomEvent H D v) =
      Set.univ.pi fun e ↦ if e ∈ S.biUnion (notDomBlock H D) then {false} else Set.univ := by
    ext ω
    simp only [Set.mem_iInter, notDomEvent_def, Set.mem_univ_pi, Finset.mem_biUnion]
    refine ⟨fun h e ↦ ?_, fun h v hv e ↦ ?_⟩
    · split_ifs with he
      · rcases he with ⟨v, hv, hev⟩
        have hv_e := h v hv e
        rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd hev hn)] at hv_e
      · exact Set.mem_univ _
    · split_ifs with hev
      · have he_all := h e
        rwa [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨v, hv, hev⟩ hn)] at he_all
      · exact Set.mem_univ _
  have hsingle : ∀ (B : Finset {e : Sym2 (Fin n) // ¬ e.IsDiag}),
      (∏ e : {e : Sym2 (Fin n) // ¬ e.IsDiag},
        ProbabilityTheory.bernoulliMeasure true false p (if e ∈ B then {false} else Set.univ)) =
        (ProbabilityTheory.bernoulliMeasure true false p {false}) ^ B.card := fun B ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e ↦ e ∈ B)]
    have h1 : (Finset.univ.filter fun e ↦ e ∈ B) = B := by ext e; simp
    have h2 : ∏ e ∈ Finset.univ.filter (fun e ↦ e ∉ B),
        ProbabilityTheory.bernoulliMeasure true false p (if e ∈ B then {false} else Set.univ) = 1 :=
      Finset.prod_eq_one fun e he ↦ by
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Finset.mem_filter.mp he).2), measure_univ]
    rw [h1, h2, mul_one, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)]
  rw [hinter, edgeProdMeasure_def, Measure.pi_pi, hsingle,
    Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦
      pairwiseDisjoint_notDomBlock H D (Set.mem_univ v₁) (Set.mem_univ v₂) hne),
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ ↦ by rw [notDomEvent_def, Measure.pi_pi, hsingle]

/-- Expected value of `notDomInd H D v` for `v ∈ Finset.univ \ D` under `edgeProdMeasure n p`. -/
theorem integral_notDomInd {n : ℕ} (p : unitInterval) (H : SimpleGraph (Fin n))
    (D : Finset (Fin n)) {v : Fin n} (hv : v ∈ Finset.univ \ D) :
    ∫ ω, notDomInd H D v ω ∂(edgeProdMeasure n p) =
      (1 - (p : ℝ)) ^ (D \ H.closedNeighborFinset v).card := by
  have hind : notDomInd H D v = (notDomEvent H D v).indicator 1 := notDomInd_def H D v
  rw [hind, integral_indicator_one (measurableSet_notDomEvent H D v), measureReal_def,
    notDomEvent_def, edgeProdMeasure_def, Measure.pi_pi,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e ↦ e ∈ notDomBlock H D v)]
  have h1 : (Finset.univ.filter fun e ↦ e ∈ notDomBlock H D v) = notDomBlock H D v := by
    ext e; simp
  have h2 : ∏ e ∈ Finset.univ.filter (fun e ↦ e ∉ notDomBlock H D v),
      ProbabilityTheory.bernoulliMeasure true false p
        (if e ∈ notDomBlock H D v then {false} else Set.univ) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Finset.mem_filter.mp he).2), measure_univ]
  have hsingle : ∀ e ∈ notDomBlock H D v,
      ProbabilityTheory.bernoulliMeasure true false p
        (if e ∈ notDomBlock H D v then {false} else Set.univ) =
        ((unitInterval.toNNReal (unitInterval.symm p)) : ℝ≥0∞) := fun e he ↦ by
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd he hn)]
    exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp) rfl
  rw [h1, h2, mul_one, Finset.prod_congr rfl hsingle, Finset.prod_const, card_notDomBlock H D hv,
    ENNReal.toReal_pow, ENNReal.coe_toReal]
  simp

/-- Any configuration `ω` with `|D| + ∑ v ∉ D, notDomInd H D v ω ≤ M` yields a dominating set of
`SimpleGraph.ofEdgeIndicators ω \ H` of cardinality at most `M`. -/
theorem binomialRandom_real_dominationNumber_ge_of_notDomInd {n : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) (D : Finset (Fin n)) (M : ℝ) :
    (edgeProdMeasure n p).real
        {ω | (D.card : ℝ) + ∑ v ∈ Finset.univ \ D, notDomInd H D v ω ≤ M} ≤
      (G(Fin n, p)).real {G : SimpleGraph (Fin n) | ((G \ H).dominationNumber : ℝ) ≤ M} := by
  classical
  rw [SimpleGraph.binomialRandom_eq_map_pi_bernoulli (Fin n) p]
  change (edgeProdMeasure n p).real _ ≤
    ((edgeProdMeasure n p).map SimpleGraph.ofEdgeIndicators).real _
  rw [measureReal_def, measureReal_def,
    Measure.map_apply SimpleGraph.measurable_ofEdgeIndicators (Set.toFinite _).measurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
  let G := SimpleGraph.ofEdgeIndicators ω
  let B : Finset (Fin n) := (Finset.univ \ D).filter fun v ↦ ω ∈ notDomEvent H D v
  let S : Finset (Fin n) := D ∪ B
  have hS_dom : (G \ H).IsDominatingSet (S : Set (Fin n)) := by
    intro v hvS
    rw [Finset.mem_coe, Finset.mem_union, not_or] at hvS
    have hv_univ : v ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS.1⟩
    have hnot : ω ∉ notDomEvent H D v := fun hmem ↦
      hvS.2 (Finset.mem_filter.mpr ⟨hv_univ, hmem⟩)
    simp only [notDomEvent_def, Set.mem_univ_pi, not_forall] at hnot
    obtain ⟨e, he_not⟩ := hnot
    split_ifs at he_not with he_mem
    · rw [notDomBlock_def, dite_eq_left hv_univ, Finset.mem_image] at he_mem
      obtain ⟨u, _, rfl⟩ := he_mem
      obtain ⟨huD, huH⟩ := Finset.mem_sdiff.mp u.2
      have hω_true : ω ⟨s(u.1, v), by
          rw [Sym2.mk_isDiag_iff]; exact fun huv ↦ hvS.1 (huv ▸ huD)⟩ = true := by
        cases hval : ω _ <;> simp_all
      refine ⟨u.1, Finset.mem_coe.mpr (Finset.mem_union_left B huD), ?_⟩
      rw [sdiff_adj]
      refine ⟨?_, fun hadjH ↦ huH ?_⟩
      · rw [SimpleGraph.adj_comm, ← SimpleGraph.mem_edgeSet]
        exact (SimpleGraph.mem_edgeSet_ofEdgeIndicators_subtype ω _).mpr hω_true
      · rw [SimpleGraph.mem_closedNeighborFinset]
        exact Or.inr hadjH
    · exact absurd (Set.mem_univ _) he_not
  have hB_card : (B.card : ℝ) = ∑ v ∈ Finset.univ \ D, notDomInd H D v ω := by
    simp only [B, notDomInd_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hmem : ω ∈ notDomEvent H D v <;> simp [hmem]
  have hdom_le : ((G \ H).dominationNumber : ℝ) ≤ (D.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast ((G \ H).dominationNumber_le_of_isDominatingSet hS_dom).trans
      (Finset.card_union_le D B)
  linarith

/-- First-moment upper bound on the failure probability of dominating `G \ H` by the image of an
injective `t`-tuple `x : Fin t → Fin n` (`collisionCount x = 0`). -/
theorem binomialRandom_real_dominationNumber_le_of_tuple_sum {t n : ℕ}
    (p : unitInterval) (H : SimpleGraph (Fin n))
    {x : Fin t → Fin n} (hx_inj0 : collisionCount x = 0)
    {f : Fin n → Fin n → ℝ} (hf0 : ∀ v u, 0 ≤ f v u)
    (hf_le : ∀ v ∉ Finset.univ.image x, ∀ i : Fin t,
      (if x i ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1) ≤ f v (x i))
    {B_Z M : ℝ} (hsum_le : ∑ v : Fin n, ∏ i : Fin t, f v (x i) ≤ B_Z)
    (htM : (t : ℝ) ≤ M) :
    1 - B_Z ≤ (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
      ((G \ H).dominationNumber : ℝ) ≤ M} := by
  classical
  have hx_inj : Function.Injective x := injective_of_collisionCount_eq_zero hx_inj0
  let D : Finset (Fin n) := Finset.univ.image x
  have hD_card : D.card = t := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  set μE := edgeProdMeasure n p
  let U_rem : Finset (Fin n) := Finset.univ \ D
  let L_tot : ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) → ℝ :=
    fun ω ↦ ∑ v ∈ U_rem, notDomInd H D v ω
  have hML_le : ∫ ω, L_tot ω ∂μE ≤ B_Z := by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ v ∈ U_rem, ∫ ω, notDomInd H D v ω ∂μE ≤ ∏ i : Fin t, f v (x i) := by
      intro v hv
      rw [integral_notDomInd p H D hv]
      have hcard_ge : (Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card ≤
          (D \ H.closedNeighborFinset v).card := by
        have h1 := card_filter_le_card_image_add_collisionCount x
          (Finset.univ \ H.closedNeighborFinset v)
        rw [hx_inj0, add_zero] at h1
        have hinter : Finset.univ.image x ∩ (Finset.univ \ H.closedNeighborFinset v) =
            D \ H.closedNeighborFinset v := by ext u; simp [D]
        have hfilt :
            (Finset.univ.filter fun i : Fin t ↦ x i ∈ Finset.univ \ H.closedNeighborFinset v) =
              Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v := by
          ext i; simp
        rwa [hinter, hfilt] at h1
      have hprod_eq : (∏ i : Fin t, (if x i ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1)) =
          (1 - (p : ℝ)) ^
            (Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v),
            (if x i ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1) =
            (1 - (p : ℝ)) ^
              (Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦
            ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_filter.mp hi).2 hn)
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ x i ∉ H.closedNeighborFinset v),
            (if x i ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi ↦
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Finset.mem_filter.mp hi).2)
        rw [h1, h2, mul_one]
      have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
      calc (1 - (p : ℝ)) ^ (D \ H.closedNeighborFinset v).card
          ≤ (1 - (p : ℝ)) ^
              (Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card :=
            pow_le_pow_of_le_one h1p_nn (by linarith [unitInterval.nonneg p]) hcard_ge
        _ = ∏ i : Fin t, (if x i ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1) :=
            hprod_eq.symm
        _ ≤ ∏ i : Fin t, f v (x i) := Finset.prod_le_prod₀
            (fun i _ ↦ by split_ifs <;> linarith [unitInterval.le_one p])
            (fun i _ ↦ hf_le v (Finset.mem_sdiff.mp hv).2 i)
    calc ∑ v ∈ U_rem, ∫ ω, notDomInd H D v ω ∂μE
        ≤ ∑ v ∈ U_rem, ∏ i : Fin t, f v (x i) := Finset.sum_le_sum hterm
      _ ≤ ∑ v : Fin n, ∏ i : Fin t, f v (x i) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ U_rem) fun v _ _ ↦ Finset.prod_nonneg fun i _ ↦ hf0 v (x i)
      _ ≤ B_Z := hsum_le
  have hbad_le : μE.real {ω | 1 ≤ L_tot ω} ≤ B_Z := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μE) (f := L_tot)
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun v _ ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      Integrable.of_finite (ε := 1)
    rw [one_mul] at hmk; exact hmk.trans hML_le
  have hsub_good : {ω | 1 ≤ L_tot ω}ᶜ ⊆
      {ω | (D.card : ℝ) + ∑ v ∈ U_rem, notDomInd H D v ω ≤ M} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    have hL0 : ∑ v ∈ U_rem, notDomInd H D v ω = 0 := by
      have hnat_sum : ∑ v ∈ U_rem, notDomInd H D v ω =
          ((U_rem.filter fun v ↦ ω ∈ notDomEvent H D v).card : ℝ) := by
        simp only [notDomInd_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hmem : ω ∈ notDomEvent H D v <;> simp [hmem]
      change ∑ v ∈ U_rem, notDomInd H D v ω < 1 at hω
      rw [hnat_sum] at hω ⊢
      have hcard0 : (U_rem.filter fun v ↦ ω ∈ notDomEvent H D v).card = 0 := by
        by_contra hne0
        exact absurd (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0 :
          (1 : ℝ) ≤ ((U_rem.filter fun v ↦ ω ∈ notDomEvent H D v).card : ℝ)) (by linarith)
      simp [hcard0]
    rw [hL0, add_zero, hD_card]; exact htM
  have hgood_ge : 1 - B_Z ≤ μE.real {ω | 1 ≤ L_tot ω}ᶜ := by
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]; linarith
  exact hgood_ge.trans ((measureReal_mono hsub_good (measure_ne_top _ _)).trans
    (binomialRandom_real_dominationNumber_ge_of_notDomInd p H D _))

end CombinatorialSampling

end Papers.arxiv_2301_05386
