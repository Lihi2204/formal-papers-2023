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

public import Papers.arxiv_2301_05386.GeneralBounds
public import Papers.arxiv_2301_05386.DenseSublinearBounds
public import Papers.arxiv_2301_05386.DenseUpperBounds
public import Papers.arxiv_2301_05386.SparseIsolatedEdges

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation

/-!
# Main Theorem: Asymptotic Equivalence for Robust Domination

This module formalizes Theorem 1 (, Section 2) of Ghurumuruhan Ganesan,
*Robust Domination in Random Graphs* (`arXiv:2301.05386`), establishing convergence in probability
`((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) → 1` under `G(Fin n, p n)`:

1. **Counterexample at `p₀ = 1` without `u_n → ∞` (`counterexample_theorem1_near_one`)**: for
   `p(n) = 1 - 1 / n ^ 3` (`n ≥ 2`) and `H(n) = ⊥`, all literal hypotheses of Theorem 1 hold
   (`n * p(n) → ∞`, `p(n) ≤ 1 - 1 / n ^ 3`, `p(n) → 1`, and `Δ(n) = m(n) = 0`), while
   `uFun n (p n) (p n) ≤ 1 / 3` for `n ≥ 4` and `(G \ ⊥).dominationNumber ≥ 1`, so
   `(G(Fin n, p n)).real {G | |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| < 1 / 2}`
   converges to `0` rather than `1`.
2. **Repaired main theorem (`theorem1_repaired`)**: adding the diverging-scale hypothesis
   `uFun n (p n) (p n) → ∞` (which holds automatically whenever `p₀ < 1`), convergence in
   probability `((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) → 1` holds for all
   `p₀ ∈ [0, 1]` whenever either `Δ(n) / (n * (1 - p(n))) → 0` or
   `m(n) / (n * uFun n (p n) (p n) * (1 - p(n))) → 0`.
3. **Sub-unit limit corollary (`theorem1_of_lt_one`)**: when `p₀ < 1`, `uFun n (p n) (p n) → ∞`
   follows automatically from `n * p(n) → ∞` and `p(n) → p₀`, recovering Theorem 1 without an
   explicit scale-divergence assumption.

## Main declarations

- `Papers.arxiv_2301_05386.counterexample_theorem1_near_one`: counterexample showing the necessity
  of `uFun n (p n) (p n) → ∞` in Theorem 1 when `p₀ = 1`.
- `Papers.arxiv_2301_05386.theorem1_repaired`: repaired Theorem 1 under
  `uFun n (p n) (p n) → ∞`.
- `Papers.arxiv_2301_05386.theorem1_of_lt_one`: corollary of Theorem 1 for `0 ≤ p₀ < 1`.

## Source correspondence

- `rob_dom_rev2.tex` (`arXiv:2301.05386`):
  - Section 2, Theorem 1 (, lines 400–405 & 554–560):
    `counterexample_theorem1_near_one`, `theorem1_repaired`, `theorem1_of_lt_one`.

## Formalization Notes

- **Theorem 1 (, Section 2)**: When `p₀ = 1`, the hypotheses `n * p(n) → ∞`,
  `p(n) ≤ 1 - 1 / n ^ 3`, `p(n) → 1`, and `Δ(n) = m(n) = 0` do not imply `uFun n (p n) (p n) → ∞`.
  For `p(n) = 1 - 1 / n ^ 3` and `H(n) = ⊥`, `uFun n (p n) (p n) ≤ 1 / 3` for all `n ≥ 4` while
  `γ(G \ ⊥) ≥ 1`, so `γ(G \ H) / uFun n (p n) (p n) ≥ 3` deterministically
  (`counterexample_theorem1_near_one`). Adding `uFun n (p n) (p n) → ∞` yields the valid
  convergence theorem (`theorem1_repaired`), and for `p₀ < 1` this divergence holds automatically
  (`theorem1_of_lt_one`).
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Counterexample at `p₀ = 1` without `u_n → ∞` -/

section Counterexample

private noncomputable def nearOneProbSeq (n : ℕ) : unitInterval :=
  if hn : 2 ≤ n then
    ⟨1 - 1 / (n : ℝ) ^ 3,
      by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
          have hpow : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
          linarith
        have hpos : 0 < 1 / (n : ℝ) ^ 3 := by positivity
        have hle1 : 1 / (n : ℝ) ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith,
      by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpos : 0 < 1 / (n : ℝ) ^ 3 := by positivity
        linarith⟩
  else 0

private lemma nearOneProbSeq_apply_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    (nearOneProbSeq n : ℝ) = 1 - 1 / (n : ℝ) ^ 3 := by
  simp [nearOneProbSeq, hn]

private lemma uFun_nearOneProbSeq_bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < uFun n (nearOneProbSeq n) (nearOneProbSeq n) ∧
      uFun n (nearOneProbSeq n) (nearOneProbSeq n) ≤ 1 / 3 := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn3_ge : (64 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hpow : (4 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn4 3
    linarith
  have hp_eq : (nearOneProbSeq n : ℝ) = 1 - 1 / (n : ℝ) ^ 3 :=
    nearOneProbSeq_apply_of_ge_two (by omega)
  have h1p_eq : 1 - (nearOneProbSeq n : ℝ) = 1 / (n : ℝ) ^ 3 := by linarith
  have h1p_pos : 0 < 1 - (nearOneProbSeq n : ℝ) := by rw [h1p_eq]; positivity
  have h1p_lt1 : 1 - (nearOneProbSeq n : ℝ) < 1 := by
    rw [h1p_eq, div_lt_one (by positivity)]; linarith
  have habs_log : |Real.log (1 - (nearOneProbSeq n : ℝ))| = 3 * Real.log (n : ℝ) := by
    rw [abs_of_neg (Real.log_neg h1p_pos h1p_lt1), h1p_eq, one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hp_ge : (7 / 8 : ℝ) ≤ (nearOneProbSeq n : ℝ) := by
    have hdiv : 1 / (n : ℝ) ^ 3 ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hnp_gt1 : 1 < (n : ℝ) * (nearOneProbSeq n : ℝ) := by nlinarith
  have hnp_le_n : (n : ℝ) * (nearOneProbSeq n : ℝ) ≤ (n : ℝ) := by
    nlinarith [unitInterval.le_one (nearOneProbSeq n)]
  have hlog_np_pos : 0 < Real.log ((n : ℝ) * (nearOneProbSeq n : ℝ)) := Real.log_pos hnp_gt1
  have hlog_np_le : Real.log ((n : ℝ) * (nearOneProbSeq n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) hnp_le_n
  rw [uFun_def, habs_log]
  refine ⟨div_pos hlog_np_pos (by positivity), ?_⟩
  calc Real.log ((n : ℝ) * (nearOneProbSeq n : ℝ)) / (3 * Real.log (n : ℝ))
      ≤ Real.log (n : ℝ) / (3 * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right hlog_np_le (by positivity)
    _ = 1 / 3 := by field_simp [hlogn_pos.ne']

/-- **Counterexample to Theorem 1 when `p₀ = 1` without `u_n → ∞`**:
taking `p(n) = 1 - 1 / n ^ 3` (`n ≥ 2`) and `H(n) = ⊥`, every literal hypothesis of Theorem 1
holds (`n * p(n) → ∞`, `p(n) ≤ 1 - 1 / n ^ 3`, `p(n) → 1`, and `Δ(n) = m(n) = 0`), yet
`uFun n (p n) (p n) ≤ 1 / 3` for `n ≥ 4` and `(G \ ⊥).dominationNumber ≥ 1`, so
`|γ(G \ H n) / uFun n (p n) (p n) - 1| ≥ 2` deterministically and the concentration event has
probability `0`. -/
theorem counterexample_theorem1_near_one :
    ∃ (p : ℕ → unitInterval) (H : ∀ n, SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (H n).Adj),
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop ∧
      (∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3) ∧
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / ((n : ℝ) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ((H n).edgeFinset.card : ℝ) / ((n : ℝ) * uFun n (p n) (p n) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 4 ≤ n → uFun n (p n) (p n) ≤ 1 / 3) ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
            |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| < 1 / 2})
        Filter.atTop (nhds 0) := by
  refine ⟨nearOneProbSeq, fun _ ↦ ⊥, fun _ ↦ inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlin : Filter.Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    refine Filter.tendsto_atTop_mono' _ ?_ hlin
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hpow : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
      linarith
    have hp_ge : (7 / 8 : ℝ) ≤ (nearOneProbSeq n : ℝ) := by
      rw [nearOneProbSeq_apply_of_ge_two hn]
      have hdiv : 1 / (n : ℝ) ^ 3 ≤ 1 / 8 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [nearOneProbSeq_apply_of_ge_two hn]
  · have hinv0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((Filter.tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) Filter.atTop (nhds 0) := by
      simpa [one_div] using hinv0
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 3) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (nearOneProbSeq_apply_of_ge_two hn).symm
  · have hzero : (fun n : ℕ ↦
        (((⊥ : SimpleGraph (Fin n)).maxDegree : ℝ) /
          ((n : ℝ) * (1 - (nearOneProbSeq n : ℝ))))) = fun _ ↦ 0 := by
      ext n; simp
    rw [hzero]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    dsimp only
    have hcard : ∀ [inst : Fintype (⊥ : SimpleGraph (Fin n)).edgeSet],
        (⊥ : SimpleGraph (Fin n)).edgeFinset.card = 0 := fun [_] ↦
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he; cases e; exact he)
    symm
    rw [div_eq_zero_iff]
    left
    exact Nat.cast_eq_zero.mpr (by convert @hcard _)
  · intro n hn
    exact (uFun_nearOneProbSeq_bounds hn).2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    obtain ⟨hu_pos, hu_le⟩ := uFun_nearOneProbSeq_bounds hn
    have hempty : {G : SimpleGraph (Fin n) |
        |((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
          uFun n (nearOneProbSeq n) (nearOneProbSeq n) - 1| < 1 / 2} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hdom1 : (1 : ℝ) ≤ ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) := by
        exact_mod_cast (G \ (⊥ : SimpleGraph (Fin n))).one_le_dominationNumber_of_nonempty
      have hdiv3 :
          3 ≤ ((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
            uFun n (nearOneProbSeq n) (nearOneProbSeq n) := by
        rw [le_div_iff₀ hu_pos]
        linarith
      have habs := le_abs_self
        (((G \ (⊥ : SimpleGraph (Fin n))).dominationNumber : ℝ) /
          uFun n (nearOneProbSeq n) (nearOneProbSeq n) - 1)
      linarith
    rw [hempty, measureReal_empty]

end Counterexample

/-! ### 2. Analytic and lower-tail convergence helpers -/

section AnalyticAndLowerTail

private lemma tendsto_log_div_self :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private lemma log_rpow_le_mul_sqrt_aux {y c : ℝ} (hy : 1 ≤ y) (hc : 0 < c) :
    (Real.log y) ^ c ≤ (2 * c) ^ c * y ^ (1 / 2 : ℝ) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hα : 0 < 1 / (2 * c) := by positivity
  have h1 : Real.log y ≤ (2 * c) * y ^ (1 / (2 * c)) := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / (2 * c)))
    have hrpow : (1 / (2 * c)) * Real.log y = Real.log (y ^ (1 / (2 * c))) :=
      (Real.log_rpow hy_pos _).symm
    have hdiv : Real.log y ≤ y ^ (1 / (2 * c)) / (1 / (2 * c)) :=
      (le_div_iff₀' hα).mpr (by linarith)
    exact hdiv.trans_eq (by field_simp [hc.ne'])
  calc (Real.log y) ^ c
      ≤ ((2 * c) * y ^ (1 / (2 * c))) ^ c := Real.rpow_le_rpow hlog_nn h1 hc.le
    _ = (2 * c) ^ c * (y ^ (1 / (2 * c))) ^ c :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hy_pos.le _)
    _ = (2 * c) ^ c * y ^ ((1 / (2 * c)) * c) := by rw [← Real.rpow_mul hy_pos.le]
    _ = (2 * c) ^ c * y ^ (1 / 2 : ℝ) := by congr 2; field_simp [hc.ne']

private lemma tendsto_log_log_lamB_div_log_lamA {p : ℕ → unitInterval}
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
          Real.log ((n : ℝ) * (p n : ℝ)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c : ℝ := max 1 (1 / ε)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc : 0 < c := zero_lt_one.trans_le hc1
  let C₁ : ℝ := 2 * (4 * c) ^ (4 * c) + 1
  let C₂ : ℝ := 4 * (6 * c) ^ (6 * c) + 1
  let B : ℝ := max (max 65 C₁) C₂
  filter_upwards [Filter.eventually_ge_atTop 4,
    hnp.eventually_ge_atTop B,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop B,
    hp_ub] with n hn4 hlamA_ge hn_gt_B hp_hi
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hB_ge65 : 65 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have h1_lt_lamA : 1 < (n : ℝ) * (p n : ℝ) := by linarith
  have hlamA_pos : 0 < (n : ℝ) * (p n : ℝ) := by linarith
  have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hlamA_pos hn_pos.le
  have hp_lt1 : (p n : ℝ) < 1 := by
    have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
    linarith
  have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
  have habs_log : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
    abs_of_neg (Real.log_neg h1p_pos (by linarith))
  have hp_le_abs : (p n : ℝ) ≤ |Real.log (1 - (p n : ℝ))| := by
    rw [habs_log]; exact le_neg_log_one_sub hp_lt1
  have hlamA_le_lamB : (n : ℝ) * (p n : ℝ) ≤ (n : ℝ) * |Real.log (1 - (p n : ℝ))| :=
    mul_le_mul_of_nonneg_left hp_le_abs hn_pos.le
  have hlamB_pos : 0 < (n : ℝ) * |Real.log (1 - (p n : ℝ))| := by linarith
  have hlog_lamA_pos : 0 < Real.log ((n : ℝ) * (p n : ℝ)) := Real.log_pos h1_lt_lamA
  have hlog_lamB_gt1 : 1 < Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|) := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) * |Real.log (1 - (p n : ℝ))| := by linarith
    have hlog16 : 1 < Real.log 16 := by
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h; exact h
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith
    exact hlog16.trans_le (Real.log_le_log (by norm_num) h16)
  have hlog_lamB_pos : 0 < Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|) := by linarith
  have hlog_rpow_lt :
      (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ c < (n : ℝ) * (p n : ℝ) := by
    by_cases hp_half : (p n : ℝ) ≤ 1 / 2
    · have habs_le2p : |Real.log (1 - (p n : ℝ))| ≤ 2 * (p n : ℝ) := by
        rw [habs_log]; exact neg_log_one_sub_le_two_mul hp_pos.le hp_half
      have hlamB_le2 :
          (n : ℝ) * |Real.log (1 - (p n : ℝ))| ≤ 2 * ((n : ℝ) * (p n : ℝ)) := by nlinarith
      have hstep1 :
          (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ c ≤
            (Real.log (2 * ((n : ℝ) * (p n : ℝ)))) ^ c :=
        Real.rpow_le_rpow hlog_lamB_pos.le (Real.log_le_log hlamB_pos hlamB_le2) hc.le
      have hstep2 := log_rpow_le_mul_sqrt_aux (y := 2 * ((n : ℝ) * (p n : ℝ))) (c := c)
        (by linarith) hc
      have hC₁ : C₁ ≤ (n : ℝ) * (p n : ℝ) :=
        (le_trans (le_max_right _ _) (le_max_left _ _)).trans hlamA_ge
      set A : ℝ := (2 * c) ^ c
      set r : ℝ := (2 * ((n : ℝ) * (p n : ℝ))) ^ (1 / 2 : ℝ)
      set lamA : ℝ := (n : ℝ) * (p n : ℝ)
      have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
      have hr_nn : 0 ≤ r := Real.rpow_nonneg (by positivity) _
      have hA_sq : A ^ 2 ≤ (4 * c) ^ (4 * c) := by
        have hpow : A ^ 2 = (2 * c) ^ (2 * c) := by
          dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hpow]
        calc (2 * c) ^ (2 * c) ≤ (4 * c) ^ (2 * c) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ ≤ (4 * c) ^ (4 * c) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hr_sq : r ^ 2 = 2 * lamA := by
        dsimp only [r, lamA]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hAr_sq : (A * r) ^ 2 < lamA ^ 2 := by
        rw [mul_pow, hr_sq]; dsimp only [C₁] at hC₁; nlinarith
      have hAr_lt : A * r < lamA := by nlinarith
      exact (hstep1.trans hstep2).trans_lt hAr_lt
    · push Not at hp_half
      have habs_le_3logn : |Real.log (1 - (p n : ℝ))| ≤ 3 * Real.log (n : ℝ) := by
        have h1n3 : 1 / (n : ℝ) ^ 3 ≤ 1 - (p n : ℝ) := by linarith
        have hlog_ge := Real.log_le_log (by positivity : 0 < 1 / (n : ℝ) ^ 3) h1n3
        rw [one_div, Real.log_inv, Real.log_pow] at hlog_ge
        push_cast at hlog_ge; rw [habs_log]; linarith
      have hlamB_le_n3 : (n : ℝ) * |Real.log (1 - (p n : ℝ))| ≤ (n : ℝ) ^ 3 := by
        have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) :=
          (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
        have h1 : (n : ℝ) * |Real.log (1 - (p n : ℝ))| ≤ (n : ℝ) * (3 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (habs_le_3logn.trans (by linarith)) hn_pos.le
        have h2 : (n : ℝ) * (3 * (n : ℝ)) ≤ (n : ℝ) ^ 3 := by nlinarith
        exact h1.trans h2
      have hlamB_log : Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|) ≤ 3 * Real.log (n : ℝ) := by
        have h := Real.log_le_log hlamB_pos hlamB_le_n3
        rw [Real.log_pow] at h; push_cast at h; exact h
      have hstep1 :
          (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ c ≤ (3 * Real.log (n : ℝ)) ^ c :=
        Real.rpow_le_rpow hlog_lamB_pos.le hlamB_log hc.le
      have hstep2 :
          (3 * Real.log (n : ℝ)) ^ c ≤ (6 * c) ^ c * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h3 : (3 * Real.log (n : ℝ)) ^ c = 3 ^ c * (Real.log (n : ℝ)) ^ c :=
          Real.mul_rpow (by positivity) (Real.log_nonneg (by linarith))
        have hsqrt := log_rpow_le_mul_sqrt_aux (y := (n : ℝ)) (c := c) (by linarith) hc
        have h32 : 3 ^ c * (2 * c) ^ c = (6 * c) ^ c := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]; ring_nf
        rw [h3]
        calc 3 ^ c * (Real.log (n : ℝ)) ^ c
            ≤ 3 ^ c * ((2 * c) ^ c * (n : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)
          _ = (6 * c) ^ c * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← mul_assoc, h32]
      have hC₂ : C₂ < (n : ℝ) := (le_max_right _ _).trans_lt hn_gt_B
      set A : ℝ := (6 * c) ^ c
      set r : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
      have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
      have hr_nn : 0 ≤ r := Real.rpow_nonneg hn_pos.le _
      have hA_sq : A ^ 2 ≤ (6 * c) ^ (6 * c) := by
        have hpow : A ^ 2 = (6 * c) ^ (2 * c) := by
          dsimp only [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hr_sq : r ^ 2 = (n : ℝ) := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hAr_sq : (A * r) ^ 2 < ((n : ℝ) / 2) ^ 2 := by
        rw [mul_pow, hr_sq]; dsimp only [C₂] at hC₂; nlinarith
      have hAr_lt : A * r < (n : ℝ) / 2 := by nlinarith
      exact (hstep1.trans hstep2).trans_lt (hAr_lt.trans (by nlinarith))
  have hlog_lt :
      c * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) <
        Real.log ((n : ℝ) * (p n : ℝ)) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hlog_lamB_pos c) hlog_rpow_lt
    rwa [Real.log_rpow hlog_lamB_pos] at h1
  have hnonneg :
      0 ≤ Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
        Real.log ((n : ℝ) * (p n : ℝ)) :=
    div_nonneg (Real.log_nonneg hlog_lamB_gt1.le) hlog_lamA_pos.le
  have hlt_eps :
      Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
        Real.log ((n : ℝ) * (p n : ℝ)) < ε := by
    rw [div_lt_iff₀ hlog_lamA_pos]
    have hmul : 1 ≤ ε * c := by
      have hdiv := (div_le_iff₀' hε).mp (le_max_right (1 : ℝ) (1 / ε))
      linarith
    have hlog2_pos : 0 < Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) :=
      Real.log_pos hlog_lamB_gt1
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hlt_eps

private lemma tendsto_lower_deviation_zero {p : ℕ → unitInterval}
    (H : ∀ n, SimpleGraph (Fin n))
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3)
    (hu_lim : Filter.Tendsto (fun n : ℕ ↦ uFun n (p n) (p n)) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ((G \ H n).dominationNumber : ℝ) ≤ (1 - ε) * uFun n (p n) (p n)})
      Filter.atTop (nhds 0) := by
  obtain ⟨lam₀, hlam₀_pos, hlem1a⟩ := lemma1a_lower_deviation (θ := 3) (by norm_num)
  have hratio_lim := tendsto_log_log_lamB_div_log_lamA hnp hp_ub
  have h3ratio : Filter.Tendsto
      (fun n : ℕ ↦ 3 * (Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
        Real.log ((n : ℝ) * (p n : ℝ)))) Filter.atTop (nhds 0) := by
    simpa using hratio_lim.const_mul 3
  have hexp_lim : Filter.Tendsto
      (fun n : ℕ ↦
        Real.exp (-(3 * (n : ℝ) / 8) *
          ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
            ((n : ℝ) * (p n : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hlamB_atTop : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) * |Real.log (1 - (p n : ℝ))|) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' _ ?_ hnp
      filter_upwards [Filter.eventually_ge_atTop 2, hnp.eventually_gt_atTop 0, hp_ub]
        with n hn2 hnp_pos hp_hi
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
      have hp_lt1 : (p n : ℝ) < 1 := by
        have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
        linarith
      have habs : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
        abs_of_neg (Real.log_neg (sub_pos.mpr hp_lt1) (sub_lt_self 1 hp_pos))
      exact mul_le_mul_of_nonneg_left (by rw [habs]; exact le_neg_log_one_sub hp_lt1) hn_pos.le
    have hlog3_atTop : Filter.Tendsto
        (fun n : ℕ ↦ (3 / 8 : ℝ) * (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ))
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).comp
        (Real.tendsto_log_atTop.comp hlamB_atTop)).const_mul_atTop (by norm_num)
    have harg_atTop : Filter.Tendsto
        (fun n : ℕ ↦
          (3 * (n : ℝ) / 8) *
            ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
              ((n : ℝ) * (p n : ℝ))))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' _ ?_ hlog3_atTop
      filter_upwards [Filter.eventually_ge_atTop 2, hnp.eventually_gt_atTop 1, hp_ub]
        with n hn2 hlamA_gt1 hp_hi
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlamA_pos : 0 < (n : ℝ) * (p n : ℝ) := by linarith
      have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hlamA_pos hn_pos.le
      have hp_lt1 : (p n : ℝ) < 1 := by
        have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
        linarith
      have hlamB_gt1 : 1 < (n : ℝ) * |Real.log (1 - (p n : ℝ))| := by
        have habs : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
          abs_of_neg (Real.log_neg (sub_pos.mpr hp_lt1) (sub_lt_self 1 hp_pos))
        have hp_le_abs : (p n : ℝ) ≤ |Real.log (1 - (p n : ℝ))| := by
          rw [habs]; exact le_neg_log_one_sub hp_lt1
        have hle := mul_le_mul_of_nonneg_left hp_le_abs hn_pos.le
        linarith
      have hlog3_nn : 0 ≤ (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) :=
        Real.rpow_nonneg (Real.log_nonneg hlamB_gt1.le) _
      have h1_le_div : 1 ≤ (n : ℝ) / ((n : ℝ) * (p n : ℝ)) := by
        rw [one_le_div hlamA_pos]
        nlinarith [unitInterval.le_one (p n)]
      calc (3 / 8 : ℝ) * (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ)
          = (3 / 8 : ℝ) * 1 * (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) := by ring
        _ ≤ (3 / 8 : ℝ) * ((n : ℝ) / ((n : ℝ) * (p n : ℝ))) *
              (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le_div (by norm_num)) hlog3_nn
        _ = (3 * (n : ℝ) / 8) *
              ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
                ((n : ℝ) * (p n : ℝ))) := by ring
    have hneg_atBot : Filter.Tendsto
        (fun n : ℕ ↦
          -(3 * (n : ℝ) / 8) *
            ((Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) ^ (3 : ℝ) /
              ((n : ℝ) * (p n : ℝ))))
        Filter.atTop Filter.atBot := by
      have h := Filter.tendsto_neg_atTop_atBot.comp harg_atTop
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; ring
    exact Real.tendsto_exp_atBot.comp hneg_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    hnp.eventually_ge_atTop lam₀,
    hp_ub,
    hu_lim.eventually_gt_atTop 0,
    h3ratio.eventually (Metric.ball_mem_nhds 0 hε)] with n hn1 hlamA_ge hp_hi hu_pos hball
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp_lo : lam₀ / (n : ℝ) ≤ (p n : ℝ) := (div_le_iff₀' hn_pos).mpr hlamA_ge
  have hlow := hlem1a n (p n) (H n) hn1 hp_lo hp_hi
  dsimp only at hlow
  have h3lt : 3 * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
      Real.log ((n : ℝ) * (p n : ℝ)) < ε := by
    rw [Real.dist_eq, sub_zero] at hball
    have h := (abs_lt.mp hball).2
    linarith [show 3 * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
      Real.log ((n : ℝ) * (p n : ℝ)) =
      3 * (Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
        Real.log ((n : ℝ) * (p n : ℝ))) by ring]
  let B : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      uFun n (p n) (p n) *
          (1 - 3 * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
            Real.log ((n : ℝ) * (p n : ℝ))) ≤
        ((G \ H n).dominationNumber : ℝ)}
  have hsub : {G : SimpleGraph (Fin n) |
      ((G \ H n).dominationNumber : ℝ) ≤ (1 - ε) * uFun n (p n) (p n)} ⊆ Bᶜ := by
    intro G hG hB
    simp only [B, Set.mem_ofPred_eq] at hG hB
    have hlt : (1 - ε) * uFun n (p n) (p n) <
        uFun n (p n) (p n) *
          (1 - 3 * Real.log (Real.log ((n : ℝ) * |Real.log (1 - (p n : ℝ))|)) /
            Real.log ((n : ℝ) * (p n : ℝ))) := by
      nlinarith
    exact hlt.not_ge (hB.trans hG)
  have hcompl := measureReal_compl_of_prob (G(Fin n, p n)) (Set.toFinite B).measurableSet
  have hmono := measureReal_mono (μ := G(Fin n, p n)) hsub
  linarith

end AnalyticAndLowerTail

/-! ### 3. Upper-deviation bounds under small maximum degree across all regimes -/

section UpperDeviationMaxDegree

private lemma upper_deviation_maxDegree_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {m : ℕ → ℕ} {q : ℕ → unitInterval} {H : ∀ n, SimpleGraph (Fin (m n))}
        [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto m Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (q n : ℝ)) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n : ℕ ↦ uFun (m n) (q n) (q n)) Filter.atTop Filter.atTop →
        (∀ᶠ n : ℕ in Filter.atTop,
          ((H n).maxDegree : ℝ) ≤ δ * ((m n : ℝ) * (1 - (q n : ℝ)))) →
        Filter.Tendsto (fun n : ℕ ↦
          (G(Fin (m n), q n)).real {G : SimpleGraph (Fin (m n)) |
            (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)})
          Filter.atTop (nhds 0) := by
  let ε₁ : ℝ := ε / 12
  have hε₁ : 0 < ε₁ := by positivity
  let r₀ : ℝ := min (1 / 2) ((ε / 4) / (1 + ε))
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀1 : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  have hscale : (1 + 6 * ε₁) / (1 - r₀) < 1 + ε := by
    rw [div_lt_iff₀ h1r₀]
    have hr₀_le : r₀ ≤ (ε / 4) / (1 + ε) := min_le_right _ _
    have hmul : r₀ * (1 + ε) ≤ ε / 4 := (le_div_iff₀ (by positivity)).mp hr₀_le
    dsimp only [ε₁]
    linarith
  obtain ⟨lam₁, lam₂, _, hlam₂, hlem2a⟩ := lemma2a_upper_deviation hr₀0 hr₀1 hε₁
  refine ⟨r₀ / 2, by positivity, fun {m q H} _ hm hm_np hq_lim hu_lim hΔ_small ↦ ?_⟩
  let p_cap : ℝ := min (1 / 2) (1 - Real.exp (-ε₁ ^ 2 * (1 - r₀) / 16))
  have hp_cap_pos : 0 < p_cap := by
    refine lt_min (by norm_num) ?_
    have hexp_lt1 : Real.exp (-ε₁ ^ 2 * (1 - r₀) / 16) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hε₁])
    linarith
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 / ((m n : ℝ) * (q n : ℝ)) ^ (ε₁ / 2)) Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto
        (fun n : ℕ ↦ ((m n : ℝ) * (q n : ℝ)) ^ (ε₁ / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 2)).comp hm_np
    have hinv0 : Filter.Tendsto
        (fun n : ℕ ↦ (((m n : ℝ) * (q n : ℝ)) ^ (ε₁ / 2))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hrpow
    simpa [one_div] using hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hm.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop (2 / r₀),
    hm_np.eventually_ge_atTop lam₁,
    hq_lim.eventually (Metric.ball_mem_nhds 0 hp_cap_pos),
    hu_lim.eventually_gt_atTop 0,
    hΔ_small] with n hm1 hm_large hmq_ge hq_ball hu_pos hΔ
  dsimp only [Function.comp_apply] at hm_large
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  have hΔ_bound : ((H n).maxDegree : ℝ) ≤ r₀ * (m n : ℝ) - 1 := by
    have h1q_le1 : 1 - (q n : ℝ) ≤ 1 := sub_le_self _ (q n).2.1
    have h1 : ((H n).maxDegree : ℝ) ≤ (r₀ / 2) * (m n : ℝ) := hΔ.trans (by nlinarith)
    have h2 : 1 ≤ (r₀ / 2) * (m n : ℝ) := by
      have hdiv := (div_le_iff₀' hr₀0).mp hm_large
      linarith
    linarith
  have hq_lo : lam₁ / (m n : ℝ) ≤ (q n : ℝ) := (div_le_iff₀' hm_pos).mpr hmq_ge
  have hq_hi : (q n : ℝ) ≤ p_cap := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (q n).2.1] at hq_ball
    exact hq_ball.le
  have h2a := hlem2a (m n) (q n) (H n) hm1 hΔ_bound hq_lo hq_hi
  have hmin_le :
      min
          (Real.exp (-lam₂ * (m n : ℝ) /
            (4 * ((m n : ℝ) * (q n : ℝ)) ^ ((1 + 4 * ε₁) / (1 - r₀)))))
          (1 / ((m n : ℝ) * (q n : ℝ)) ^ (ε₁ / 2)) ≤
        1 / ((m n : ℝ) * (q n : ℝ)) ^ (ε₁ / 2) :=
    min_le_right _ _
  let B : Set (SimpleGraph (Fin (m n))) :=
    {G : SimpleGraph (Fin (m n)) |
      ((G \ H n).dominationNumber : ℝ) ≤
        (1 + 6 * ε₁) * uFun (m n) (q n) (q n) / (1 - r₀)}
  have hsub : {G : SimpleGraph (Fin (m n)) |
      (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)} ⊆ Bᶜ := by
    intro G hG hB
    simp only [B, Set.mem_ofPred_eq] at hG hB
    have hlt : (1 + 6 * ε₁) * uFun (m n) (q n) (q n) / (1 - r₀) <
        (1 + ε) * uFun (m n) (q n) (q n) := by
      have h1 : (1 + 6 * ε₁) * uFun (m n) (q n) (q n) / (1 - r₀) =
          ((1 + 6 * ε₁) / (1 - r₀)) * uFun (m n) (q n) (q n) := by ring
      rw [h1]
      exact mul_lt_mul_of_pos_right hscale hu_pos
    exact hlt.not_ge (hG.trans hB)
  have hcompl := measureReal_compl_of_prob (G(Fin (m n), q n)) (Set.toFinite B).measurableSet
  have hmono := measureReal_mono (μ := G(Fin (m n), q n)) hsub
  linarith

private lemma interior_uFun_scale_lt {m : ℕ} {q : unitInterval} {p_lo p_hi c ε : ℝ}
    (hp_lo_pos : 0 < p_lo) (hp_hi_lt1 : p_hi < 1) (hε : 0 < ε) (hc_pos : 0 < c)
    (hc_quarter : c ≤ 1 / 4) (hc_eps : c ≤ ε / 4) (hc_plo : c ≤ p_lo / 4)
    (hc_L1 : c ≤ (1 - p_hi) * |Real.log (1 - p_lo)| / 4)
    (hc_L2 : c ≤ (ε / 2) * (|Real.log (1 - p_lo)| / 2) * (1 - p_hi) / (2 * (1 + ε / 2)))
    (hq_ge : p_lo ≤ (q : ℝ)) (hq_le : (q : ℝ) ≤ p_hi)
    (hmq_gt1 : 1 < (m : ℝ) * (q : ℝ)) :
    (1 + c) * uFun m q ((q : ℝ) * (1 - c) - c) < (1 + ε) * uFun m q q := by
  have h1phi : 0 < 1 - p_hi := sub_pos.mpr hp_hi_lt1
  let L_lo : ℝ := |Real.log (1 - p_lo)|
  have hL_lo_pos : 0 < L_lo :=
    abs_pos.mpr (Real.log_neg (by linarith) (by linarith)).ne
  let y : ℝ := (q : ℝ) * (1 - c) - c
  have hy_ge : p_lo / 2 ≤ y := by dsimp only [y]; nlinarith
  have hy_le_q : y ≤ (q : ℝ) := by dsimp only [y]; nlinarith
  have hy_pos : 0 < y := by linarith
  have h1q_pos : 0 < 1 - (q : ℝ) := by linarith
  have h1y_pos : 0 < 1 - y := by linarith
  have habs_q : |Real.log (1 - (q : ℝ))| = -Real.log (1 - (q : ℝ)) :=
    abs_of_neg (Real.log_neg h1q_pos (by linarith))
  have habs_y : |Real.log (1 - y)| = -Real.log (1 - y) :=
    abs_of_neg (Real.log_neg h1y_pos (by linarith))
  have hL_lo_le : L_lo ≤ |Real.log (1 - (q : ℝ))| := by
    dsimp only [L_lo]
    rw [abs_of_neg (Real.log_neg (by linarith) (by linarith)), habs_q]
    linarith [Real.log_le_log h1q_pos (by linarith : 1 - (q : ℝ) ≤ 1 - p_lo)]
  have hlog_diff : |Real.log (1 - (q : ℝ))| - |Real.log (1 - y)| ≤ 2 * c / (1 - p_hi) := by
    rw [habs_q, habs_y]
    have h1 : Real.log (1 - y) - Real.log (1 - (q : ℝ)) =
        Real.log ((1 - y) / (1 - (q : ℝ))) := (Real.log_div h1y_pos.ne' h1q_pos.ne').symm
    have h2 : Real.log ((1 - y) / (1 - (q : ℝ))) ≤ (1 - y) / (1 - (q : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h1y_pos h1q_pos)
    have h3 : (1 - y) / (1 - (q : ℝ)) - 1 = ((q : ℝ) - y) / (1 - (q : ℝ)) := by
      field_simp [h1q_pos.ne']; ring
    have hqy_le : (q : ℝ) - y ≤ 2 * c := by
      dsimp only [y]; nlinarith [q.2.2]
    have h4 : ((q : ℝ) - y) / (1 - (q : ℝ)) ≤ 2 * c / (1 - p_hi) :=
      div_le_div₀ (by positivity) hqy_le h1phi (by linarith)
    linarith
  have habs_y_ge : L_lo / 2 ≤ |Real.log (1 - y)| := by
    have hdiv : 2 * c / (1 - p_hi) ≤ L_lo / 2 := by
      rw [div_le_div_iff₀ h1phi (by norm_num)]; dsimp only [L_lo]; linarith
    linarith
  have habs_y_pos : 0 < |Real.log (1 - y)| := by linarith
  have habs_q_pos : 0 < |Real.log (1 - (q : ℝ))| := by linarith
  have hscale_abs : (1 + c) * |Real.log (1 - (q : ℝ))| < (1 + ε) * |Real.log (1 - y)| := by
    have h1 : (1 + ε / 2) * (2 * c / (1 - p_hi)) ≤ (ε / 2) * (L_lo / 2) := by
      have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ε / 2))).mp hc_L2
      rw [mul_div_assoc', div_le_iff₀ h1phi]
      dsimp only [L_lo]; linarith
    nlinarith
  rw [uFun_def, uFun_def, mul_div_assoc', mul_div_assoc',
    div_lt_div_iff₀ habs_y_pos habs_q_pos]
  have hlog_pos : 0 < Real.log ((m : ℝ) * (q : ℝ)) := Real.log_pos hmq_gt1
  calc (1 + c) * Real.log ((m : ℝ) * (q : ℝ)) * |Real.log (1 - (q : ℝ))|
      = Real.log ((m : ℝ) * (q : ℝ)) * ((1 + c) * |Real.log (1 - (q : ℝ))|) := by ring
    _ < Real.log ((m : ℝ) * (q : ℝ)) * ((1 + ε) * |Real.log (1 - y)|) :=
        mul_lt_mul_of_pos_left hscale_abs hlog_pos
    _ = (1 + ε) * Real.log ((m : ℝ) * (q : ℝ)) * |Real.log (1 - y)| := by ring

private lemma upper_deviation_maxDegree_interior {p₀ ε : ℝ}
    (hp₀0 : 0 < p₀) (hp₀1 : p₀ < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {m : ℕ → ℕ} {q : ℕ → unitInterval} {H : ∀ n, SimpleGraph (Fin (m n))}
        [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto m Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (nhds p₀) →
        (∀ᶠ n : ℕ in Filter.atTop,
          ((H n).maxDegree : ℝ) ≤ δ * ((m n : ℝ) * (1 - (q n : ℝ)))) →
        Filter.Tendsto (fun n : ℕ ↦
          (G(Fin (m n), q n)).real {G : SimpleGraph (Fin (m n)) |
            (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)})
          Filter.atTop (nhds 0) := by
  let p_lo : ℝ := p₀ / 2
  let p_hi : ℝ := (1 + p₀) / 2
  have hp_lo_pos : 0 < p_lo := by positivity
  have hp_lo_lt : p_lo < p₀ := by dsimp only [p_lo]; linarith
  have hp_hi_gt : p₀ < p_hi := by dsimp only [p_hi]; linarith
  have hp_hi_lt1 : p_hi < 1 := by dsimp only [p_hi]; linarith
  have hp_lohi : p_lo ≤ p_hi := by linarith
  have h1phi : 0 < 1 - p_hi := sub_pos.mpr hp_hi_lt1
  let L_lo : ℝ := |Real.log (1 - p_lo)|
  have hL_lo_pos : 0 < L_lo :=
    abs_pos.mpr (Real.log_neg (by linarith) (by linarith)).ne
  let c : ℝ := min
    (min (1 / 4) (ε / 4))
    (min (p_lo / 4)
      (min ((1 - p_hi) * L_lo / 4) ((ε / 2) * (L_lo / 2) * (1 - p_hi) / (2 * (1 + ε / 2)))))
  have hc_pos : 0 < c := by positivity
  have hc_le_quarter : c ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_eps : c ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_plo : c ≤ p_lo / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_L1 : c ≤ (1 - p_hi) * L_lo / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_le_L2 : c ≤ (ε / 2) * (L_lo / 2) * (1 - p_hi) / (2 * (1 + ε / 2)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr₀_lt : c < p_lo * (1 - c) := by nlinarith
  obtain ⟨N₀, hlem2b⟩ := lemma2b_upper_deviation_uniform
    hc_pos (by linarith : c < 1) hc_pos hp_lo_pos hp_lohi hp_hi_lt1 hr₀_lt
  refine ⟨c / 2, by positivity, fun {m q H} _ hm hq_lim hΔ_small ↦ ?_⟩
  let rad : ℝ := min (p₀ - p_lo) (p_hi - p₀)
  have hrad_pos : 0 < rad := lt_min (by linarith) (by linarith)
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-c ^ 2 * (m n : ℝ) * (q n : ℝ) / 8)) Filter.atTop (nhds 0) := by
    have hmq_atTop : Filter.Tendsto
        (fun n : ℕ ↦ (c ^ 2 * p_lo / 8) * (m n : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop (by positivity)
    have hneg_atBot : Filter.Tendsto
        (fun n : ℕ ↦ -c ^ 2 * (m n : ℝ) * (q n : ℝ) / 8) Filter.atTop Filter.atBot := by
      have h1 := Filter.tendsto_neg_atTop_atBot.comp hmq_atTop
      refine Filter.tendsto_atBot_mono' _ ?_ h1
      filter_upwards [hq_lim.eventually (Metric.ball_mem_nhds p₀ hrad_pos)] with n hq_ball
      dsimp only [Function.comp_apply]
      rw [Real.dist_eq, abs_lt] at hq_ball
      have hq_ge : p_lo ≤ (q n : ℝ) := by
        linarith [hq_ball.1, show rad ≤ p₀ - p_lo from min_le_left _ _]
      have hm_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
      have hmul : (c ^ 2 * p_lo / 8) * (m n : ℝ) ≤ c ^ 2 * (m n : ℝ) * (q n : ℝ) / 8 := by
        have hstep : (c ^ 2 / 8) * (m n : ℝ) * p_lo ≤ (c ^ 2 / 8) * (m n : ℝ) * (q n : ℝ) :=
          mul_le_mul_of_nonneg_left hq_ge (by positivity)
        linarith
      linarith
    exact Real.tendsto_exp_atBot.comp hneg_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hm.eventually_ge_atTop (max N₀ 1),
    (tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop (max (2 / c) (2 / p_lo)),
    hq_lim.eventually (Metric.ball_mem_nhds p₀ hrad_pos),
    hΔ_small] with n hm_ge hm_large hq_ball hΔ
  dsimp only [Function.comp_apply] at hm_large
  have hm_N₀ : N₀ ≤ m n := (le_max_left _ _).trans hm_ge
  have hm1 : 1 ≤ m n := (le_max_right _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  rw [Real.dist_eq, abs_lt] at hq_ball
  have hq_ge : p_lo ≤ (q n : ℝ) := by
    linarith [hq_ball.1, show rad ≤ p₀ - p_lo from min_le_left _ _]
  have hq_le : (q n : ℝ) ≤ p_hi := by
    linarith [hq_ball.2, show rad ≤ p_hi - p₀ from min_le_right _ _]
  have hΔ_bound : ((H n).maxDegree : ℝ) ≤ c * (m n : ℝ) - 1 := by
    have h1q_le1 : 1 - (q n : ℝ) ≤ 1 := sub_le_self _ (q n).2.1
    have h1 : ((H n).maxDegree : ℝ) ≤ (c / 2) * (m n : ℝ) := hΔ.trans (by nlinarith)
    have h2 : 1 ≤ (c / 2) * (m n : ℝ) := by
      have hdiv := (div_le_iff₀' hc_pos).mp ((le_max_left _ _).trans hm_large)
      linarith
    linarith
  have h2b := hlem2b (m n) (q n) (H n) hm_N₀ hq_ge hq_le hΔ_bound
  have hmq_gt1 : 1 < (m n : ℝ) * (q n : ℝ) := by
    have h1 := (div_le_iff₀' hp_lo_pos).mp ((le_max_right _ _).trans hm_large)
    nlinarith
  have hlt_scale := interior_uFun_scale_lt (m := m n) (q := q n)
    hp_lo_pos hp_hi_lt1 hε hc_pos hc_le_quarter hc_le_eps hc_le_plo hc_le_L1 hc_le_L2
    hq_ge hq_le hmq_gt1
  let B : Set (SimpleGraph (Fin (m n))) :=
    {G : SimpleGraph (Fin (m n)) |
      ((G \ H n).dominationNumber : ℝ) ≤
        (1 + c) * uFun (m n) (q n) ((q n : ℝ) * (1 - c) - c)}
  have hsub : {G : SimpleGraph (Fin (m n)) |
      (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)} ⊆ Bᶜ := by
    intro G hG
    simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
    linarith
  have hcompl := measureReal_compl_of_prob (G(Fin (m n), q n)) (Set.toFinite B).measurableSet
  have hmono := measureReal_mono (μ := G(Fin (m n), q n)) hsub
  linarith

private lemma upper_deviation_maxDegree_one {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {m : ℕ → ℕ} {q : ℕ → unitInterval} {H : ∀ n, SimpleGraph (Fin (m n))}
        [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto m Filter.atTop Filter.atTop →
        (∀ᶠ n : ℕ in Filter.atTop, (q n : ℝ) < 1) →
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (nhds 1) →
        Filter.Tendsto (fun n : ℕ ↦ uFun (m n) (q n) (q n)) Filter.atTop Filter.atTop →
        (∀ᶠ n : ℕ in Filter.atTop,
          ((H n).maxDegree : ℝ) ≤ δ * ((m n : ℝ) * (1 - (q n : ℝ)))) →
        Filter.Tendsto (fun n : ℕ ↦
          (G(Fin (m n), q n)).real {G : SimpleGraph (Fin (m n)) |
            (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)})
          Filter.atTop (nhds 0) := by
  let ε₁ : ℝ := ε / 2
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C, N₀, hC, hlem2c⟩ := lemma2c_upper_deviation hε₁
  refine ⟨1, zero_lt_one, fun {m q H} _ hm hq_lt1 hq_lim hu_lim hΔ_small ↦ ?_⟩
  let thresh2c : ℝ := (2 : ℝ) ^ (-2 / ε₁ - 2)
  have hthresh2c_pos : 0 < thresh2c := Real.rpow_pos_of_pos (by norm_num) _
  have herr_lim : Filter.Tendsto
      (fun n : ℕ ↦ C / (m n : ℝ) ^ (ε₁ / 2)) Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto
        (fun n : ℕ ↦ (m n : ℝ) ^ (ε₁ / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε₁ / 2)).comp (tendsto_natCast_atTop_atTop.comp hm)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hrpow).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hm.eventually_ge_atTop (max N₀ 1),
    hq_lt1,
    hq_lim.eventually (Metric.ball_mem_nhds 1 hthresh2c_pos),
    hu_lim.eventually_gt_atTop (2 / ε),
    hΔ_small] with n hm_ge hq1 hq_ball hu_gt hΔ
  have hm_N₀ : N₀ ≤ m n := (le_max_left _ _).trans hm_ge
  have hm1 : 1 ≤ m n := (le_max_right _ _).trans hm_ge
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  have hq₁_eq : max (1 - (q n : ℝ)) (((H n).maxDegree : ℝ) / (m n : ℝ)) = 1 - (q n : ℝ) := by
    refine max_eq_left ?_
    rw [div_le_iff₀' hm_pos]
    linarith
  have hq₁_le : max (1 - (q n : ℝ)) (((H n).maxDegree : ℝ) / (m n : ℝ)) ≤ thresh2c := by
    rw [hq₁_eq]
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hq1 : (0 : ℝ) < 1 - (q n : ℝ))] at hq_ball
    exact hq_ball.le
  have h2c := hlem2c (m n) (q n) (H n) hm_N₀ hq1 hq₁_le
  rw [hq₁_eq, sub_sub_cancel] at h2c
  let B : Set (SimpleGraph (Fin (m n))) :=
    {G : SimpleGraph (Fin (m n)) |
      ((G \ H n).dominationNumber : ℝ) ≤ (1 + ε₁) * uFun (m n) (q n) (q n) + 1}
  have hsub : {G : SimpleGraph (Fin (m n)) |
      (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)} ⊆ Bᶜ := by
    intro G hG hB
    simp only [B, Set.mem_ofPred_eq] at hG hB
    have h1 : 1 < (ε / 2) * uFun (m n) (q n) (q n) := by
      have hmul := (div_lt_iff₀' hε).mp hu_gt
      linarith
    set u : ℝ := uFun (m n) (q n) (q n)
    set v : ℝ := (ε / 2) * u
    have hexp1 : (1 + ε₁) * u = u + v := by dsimp only [ε₁, v]; ring
    have hexp2 : (1 + ε) * u = u + 2 * v := by dsimp only [v]; ring
    rw [hexp1] at hB
    rw [hexp2] at hG
    have hle : u + 2 * v ≤ u + v + 1 := hG.trans hB
    have hle' : (u + v) + v ≤ (u + v) + 1 := by
      calc (u + v) + v = u + 2 * v := by ring
        _ ≤ u + v + 1 := hle
    exact h1.not_ge (le_of_add_le_add_left hle')
  have hcompl := measureReal_compl_of_prob (G(Fin (m n), q n)) (Set.toFinite B).measurableSet
  have hmono := measureReal_mono (μ := G(Fin (m n), q n)) hsub
  linarith

private lemma upper_deviation_of_maxDegree {p₀ ε : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {m : ℕ → ℕ} {q : ℕ → unitInterval} {H : ∀ n, SimpleGraph (Fin (m n))}
        [∀ n, DecidableRel (H n).Adj],
        Filter.Tendsto m Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (q n : ℝ)) Filter.atTop Filter.atTop →
        (∀ᶠ n : ℕ in Filter.atTop, (q n : ℝ) < 1) →
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (nhds p₀) →
        Filter.Tendsto (fun n : ℕ ↦ uFun (m n) (q n) (q n)) Filter.atTop Filter.atTop →
        (∀ᶠ n : ℕ in Filter.atTop,
          ((H n).maxDegree : ℝ) ≤ δ * ((m n : ℝ) * (1 - (q n : ℝ)))) →
        Filter.Tendsto (fun n : ℕ ↦
          (G(Fin (m n), q n)).real {G : SimpleGraph (Fin (m n)) |
            (1 + ε) * uFun (m n) (q n) (q n) ≤ ((G \ H n).dominationNumber : ℝ)})
          Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hp₀0 with rfl | hp₀_pos
  · obtain ⟨δ, hδ, hzero⟩ := upper_deviation_maxDegree_zero hε
    exact ⟨δ, hδ, fun hm hm_np _ hq_lim hu_lim hΔ ↦ hzero hm hm_np hq_lim hu_lim hΔ⟩
  · rcases eq_or_lt_of_le hp₀1 with rfl | hp₀_lt1
    · obtain ⟨δ, hδ, hone⟩ := upper_deviation_maxDegree_one hε
      exact ⟨δ, hδ, fun hm _ hq_lt1 hq_lim hu_lim hΔ ↦ hone hm hq_lt1 hq_lim hu_lim hΔ⟩
    · obtain ⟨δ, hδ, hint⟩ := upper_deviation_maxDegree_interior hp₀_pos hp₀_lt1 hε
      exact ⟨δ, hδ, fun hm _ _ hq_lim _ hΔ ↦ hint hm hq_lim hΔ⟩

end UpperDeviationMaxDegree

/-! ### 4. Degree-truncation reduction for the edge-count condition and Theorem 1 -/

section MainTheoremProof

private lemma uFun_eventually_le_half_self {p : ℕ → unitInterval}
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3) :
    ∀ᶠ n : ℕ in Filter.atTop, uFun n (p n) (p n) ≤ (n : ℝ) / 2 := by
  have hlog_div_np : Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ)) / ((n : ℝ) * (p n : ℝ)))
      Filter.atTop (nhds 0) := tendsto_log_div_self.comp hnp
  have hlog_div_n : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_log_div_self.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hnp.eventually_gt_atTop 1,
    hp_ub,
    hlog_div_np.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
    hlog_div_n.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8))]
    with n hn4 hnp_gt1 hp_hi hball1 hball2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnp_pos : 0 < (n : ℝ) * (p n : ℝ) := by linarith
  have hp_pos : 0 < (p n : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have hp_lt1 : (p n : ℝ) < 1 := by
    have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
    linarith
  have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
  have habs_log : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
    abs_of_neg (Real.log_neg h1p_pos (by linarith [unitInterval.nonneg (p n)]))
  have habs_pos : 0 < |Real.log (1 - (p n : ℝ))| :=
    abs_pos.mpr (Real.log_neg h1p_pos (by linarith [unitInterval.nonneg (p n)])).ne
  rw [uFun_def]
  by_cases hp_half : (p n : ℝ) ≤ 1 / 2
  · have hp_le_abs : (p n : ℝ) ≤ |Real.log (1 - (p n : ℝ))| := by
      rw [habs_log]; exact le_neg_log_one_sub hp_lt1
    have h1 : Real.log ((n : ℝ) * (p n : ℝ)) / |Real.log (1 - (p n : ℝ))| ≤
        Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_nonneg hnp_gt1.le) hp_pos hp_le_abs
    have h2 : Real.log ((n : ℝ) * (p n : ℝ)) / (p n : ℝ) =
        (n : ℝ) * (Real.log ((n : ℝ) * (p n : ℝ)) / ((n : ℝ) * (p n : ℝ))) := by
      field_simp [hn_pos.ne', hp_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_lt] at hball1
    nlinarith [hball1.2]
  · push Not at hp_half
    have hlog2_ge : 1 / 2 ≤ |Real.log (1 - (p n : ℝ))| := by
      rw [habs_log]
      have hlog_le : Real.log (1 - (p n : ℝ)) ≤ Real.log (1 / 2) :=
        Real.log_le_log h1p_pos (by linarith)
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h; exact h
      rw [one_div, Real.log_inv] at hlog_le
      linarith
    have hlog_np_le : Real.log ((n : ℝ) * (p n : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hnp_pos (by nlinarith [unitInterval.le_one (p n)])
    have h1 : Real.log ((n : ℝ) * (p n : ℝ)) / |Real.log (1 - (p n : ℝ))| ≤
        Real.log (n : ℝ) / (1 / 2) :=
      div_le_div₀ (Real.log_nonneg (by linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]))
        hlog_np_le (by norm_num) hlog2_ge
    rw [Real.dist_eq, sub_zero, abs_lt] at hball2
    have hlogn_lt : Real.log (n : ℝ) < (1 / 8) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hball2.2
    linarith

private lemma tendsto_upper_deviation_zero {p : ℕ → unitInterval}
    (H : ∀ n, SimpleGraph (Fin n)) [∀ n, DecidableRel (H n).Adj] {p₀ : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3)
    (hp_lim : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds p₀))
    (hu_lim : Filter.Tendsto (fun n : ℕ ↦ uFun n (p n) (p n)) Filter.atTop Filter.atTop)
    (hH :
      Filter.Tendsto
        (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / ((n : ℝ) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0) ∨
      Filter.Tendsto
        (fun n : ℕ ↦
          ((H n).edgeFinset.card : ℝ) / ((n : ℝ) * uFun n (p n) (p n) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (1 + ε) * uFun n (p n) (p n) ≤ ((G \ H n).dominationNumber : ℝ)})
      Filter.atTop (nhds 0) := by
  have hp_lt1_ev : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) < 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hp_ub] with n hn1 hp_hi
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have : 0 < 1 / (n : ℝ) ^ 3 := by positivity
    linarith
  rcases hH with hΔ_lim | hm_lim
  · obtain ⟨δ, hδ, hmaxdeg⟩ := upper_deviation_of_maxDegree hp₀0 hp₀1 hε
    refine hmaxdeg tendsto_id hnp hp_lt1_ev hp_lim hu_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hp_lt1_ev,
      hΔ_lim.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn1 hp_lt1 hball
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
    have hden_pos : 0 < (n : ℝ) * (1 - (p n : ℝ)) := mul_pos hn_pos h1p_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)] at hball
    exact (div_lt_iff₀ hden_pos).mp hball |>.le
  · have hε' : 0 < (3 / 4 : ℝ) * ε := by positivity
    obtain ⟨δ, hδ, hmaxdeg⟩ := upper_deviation_of_maxDegree hp₀0 hp₀1 hε'
    let η : ℝ := δ / 2
    have hη : 0 < η := by positivity
    let Q : ∀ n : ℕ, Finset (Fin n) := fun n ↦
      Finset.univ.filter fun v : Fin n ↦ ((H n).degree v : ℝ) ≤ η * ((n : ℝ) * (1 - (p n : ℝ)))
    let k : ℕ → ℕ := fun n ↦ (Q n).card
    let e : ∀ n : ℕ, Fin (k n) ≃ Q n := fun n ↦ (Q n).equivFin.symm
    let f : ∀ n : ℕ, Fin (k n) → Fin n := fun n ↦ Subtype.val ∘ e n
    let H' : ∀ n : ℕ, SimpleGraph (Fin (k n)) := fun n ↦ (H n).comap (f n)
    have hrem_ratio : Filter.Tendsto
        (fun n : ℕ ↦ ((Finset.univ \ Q n).card : ℝ) / uFun n (p n) (p n))
        Filter.atTop (nhds 0) := by
      have hscaled : Filter.Tendsto
          (fun n : ℕ ↦
            (2 / η) * (((H n).edgeFinset.card : ℝ) /
              ((n : ℝ) * uFun n (p n) (p n) * (1 - (p n : ℝ)))))
          Filter.atTop (nhds 0) := by
        simpa using hm_lim.const_mul (2 / η)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
      · filter_upwards [hu_lim.eventually_gt_atTop 0] with n hu_pos
        exact div_nonneg (Nat.cast_nonneg _) hu_pos.le
      · filter_upwards [Filter.eventually_ge_atTop 1, hp_lt1_ev, hu_lim.eventually_gt_atTop 0]
          with n hn1 hp_lt1 hu_pos
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
        have ht_pos : 0 < η * ((n : ℝ) * (1 - (p n : ℝ))) := by positivity
        have hfilt_eq : Finset.univ \ Q n =
            Finset.univ.filter fun v : Fin n ↦
              η * ((n : ℝ) * (1 - (p n : ℝ))) < ((H n).degree v : ℝ) := by
          ext v; simp [Q]
        have hmarkov := card_filter_degree_gt_mul_le_two_mul_edgeFinset (H n) ht_pos
        rw [← hfilt_eq] at hmarkov
        rw [div_le_iff₀ hu_pos]
        calc ((Finset.univ \ Q n).card : ℝ)
            ≤ 2 * ((H n).edgeFinset.card : ℝ) / (η * ((n : ℝ) * (1 - (p n : ℝ)))) := hmarkov
          _ = (2 / η) * (((H n).edgeFinset.card : ℝ) /
                ((n : ℝ) * uFun n (p n) (p n) * (1 - (p n : ℝ)))) * uFun n (p n) (p n) := by
              field_simp [hη.ne', hn_pos.ne', hu_pos.ne', h1p_pos.ne']
    have hrem_small : ∀ᶠ n : ℕ in Filter.atTop,
        ((Finset.univ \ Q n).card : ℝ) ≤ (ε / 4) * uFun n (p n) (p n) := by
      filter_upwards [hu_lim.eventually_gt_atTop 0,
        hrem_ratio.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4))]
        with n hu_pos hball
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu_pos.le)] at hball
      exact (div_lt_iff₀ hu_pos).mp hball |>.le
    have hrem_half_u : ∀ᶠ n : ℕ in Filter.atTop,
        ((Finset.univ \ Q n).card : ℝ) ≤ (1 / 2) * uFun n (p n) (p n) := by
      filter_upwards [hu_lim.eventually_gt_atTop 0,
        hrem_ratio.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hu_pos hball
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hu_pos.le)] at hball
      exact (div_lt_iff₀ hu_pos).mp hball |>.le
    have hk_bounds : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / 2 ≤ (k n : ℝ) ∧ k n ≤ n := by
      filter_upwards [hrem_half_u, uFun_eventually_le_half_self hnp hp_ub] with n hrem hu_half
      have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q n))
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      have hcast : ((Finset.univ \ Q n).card : ℝ) + (k n : ℝ) = (n : ℝ) := by
        dsimp only [k]; exact_mod_cast hsub
      refine ⟨by linarith, ?_⟩
      dsimp only [k]; omega
    have hk_atTop : Filter.Tendsto k Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      filter_upwards [hk_bounds, Filter.eventually_ge_atTop (2 * M)] with n hk hn2M
      have hk_r : (M : ℝ) ≤ (k n : ℝ) := by
        have : (2 * M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2M
        linarith [hk.1]
      exact_mod_cast hk_r
    have hk_np : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' _ ?_ (hnp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hk_bounds] with n hk
      calc (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ))
          = ((n : ℝ) / 2) * (p n : ℝ) := by ring
        _ ≤ (k n : ℝ) * (p n : ℝ) := mul_le_mul_of_nonneg_right hk.1 (p n).2.1
    have hu_k_lim :
        Filter.Tendsto (fun n : ℕ ↦ uFun (k n) (p n) (p n)) Filter.atTop Filter.atTop := by
      by_cases hp₀_lt1 : p₀ < 1
      · let p_hi : ℝ := (1 + p₀) / 2
        have hp_hi_lt1 : p_hi < 1 := by dsimp only [p_hi]; linarith
        have hp_hi_sub : 0 < p_hi - p₀ := by dsimp only [p_hi]; linarith
        have h1phi : 0 < 1 - p_hi := sub_pos.mpr hp_hi_lt1
        let L_hi : ℝ := |Real.log (1 - p_hi)|
        have hL_hi_pos : 0 < L_hi :=
          abs_pos.mpr
            (Real.log_neg h1phi (by linarith [show 0 < p_hi by dsimp only [p_hi]; linarith])).ne
        have hlog_lim : Filter.Tendsto
            (fun n : ℕ ↦ Real.log ((k n : ℝ) * (p n : ℝ)) / L_hi) Filter.atTop Filter.atTop :=
          (Real.tendsto_log_atTop.comp hk_np).atTop_div_const hL_hi_pos
        refine Filter.tendsto_atTop_mono' _ ?_ hlog_lim
        filter_upwards [hk_np.eventually_ge_atTop 1,
          hp_lim.eventually (Metric.ball_mem_nhds p₀ hp_hi_sub)]
          with n hkp_ge1 hp_ball
        rw [Real.dist_eq, abs_lt] at hp_ball
        have hk_nn : (0 : ℝ) ≤ (k n : ℝ) := Nat.cast_nonneg _
        have hp_pos : 0 < (p n : ℝ) := by nlinarith
        have hp_le : (p n : ℝ) ≤ p_hi := by linarith [hp_ball.2]
        have h1p_pos : 0 < 1 - (p n : ℝ) := by linarith
        have habs_p : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
          abs_of_neg (Real.log_neg h1p_pos (sub_lt_self 1 hp_pos))
        have habs_le : |Real.log (1 - (p n : ℝ))| ≤ L_hi := by
          dsimp only [L_hi]
          rw [habs_p, abs_of_neg (Real.log_neg h1phi
            (by linarith [show 0 < p_hi by dsimp only [p_hi]; linarith]))]
          linarith [Real.log_le_log h1phi (by linarith : 1 - p_hi ≤ 1 - (p n : ℝ))]
        have habs_pos : 0 < |Real.log (1 - (p n : ℝ))| :=
          abs_pos.mpr (Real.log_neg h1p_pos (sub_lt_self 1 hp_pos)).ne
        rw [uFun_def]
        exact div_le_div_of_nonneg_left (Real.log_nonneg hkp_ge1) habs_pos habs_le
      · push Not at hp₀_lt1
        have hp₀_eq1 : p₀ = 1 := le_antisymm hp₀1 hp₀_lt1
        rw [hp₀_eq1] at hp_lim
        have hshift :
            Filter.Tendsto (fun n : ℕ ↦ uFun n (p n) (p n) - 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) hu_lim
        refine Filter.tendsto_atTop_mono' _ ?_ hshift
        filter_upwards [Filter.eventually_ge_atTop 1, hk_bounds, hk_np.eventually_ge_atTop 1,
          hp_lt1_ev, hp_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
          with n hn1 hk hkp_ge1 hp_lt1 hp_ball
        rw [Real.dist_eq, abs_lt] at hp_ball
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hp_gt : 1 / 2 < (p n : ℝ) := by linarith [hp_ball.1]
        have hp_pos : 0 < (p n : ℝ) := by linarith
        have h1p_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr hp_lt1
        have habs_p : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
          abs_of_neg (Real.log_neg h1p_pos (sub_lt_self 1 hp_pos))
        have habs_ge : Real.log 2 ≤ |Real.log (1 - (p n : ℝ))| := by
          rw [habs_p]
          have hlog := Real.log_le_log h1p_pos (by linarith : 1 - (p n : ℝ) ≤ 1 / 2)
          rw [one_div, Real.log_inv] at hlog
          linarith
        have habs_pos : 0 < |Real.log (1 - (p n : ℝ))| :=
          lt_of_lt_of_le (Real.log_pos (by norm_num)) habs_ge
        have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by
          have hmul : (k n : ℝ) * (p n : ℝ) ≤ (k n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (unitInterval.le_one (p n)) (Nat.cast_nonneg (k n))
          linarith
        have hk_pos : 0 < (k n : ℝ) := by linarith
        have hlog_kp : Real.log ((n : ℝ) * (p n : ℝ)) - Real.log 2 ≤
            Real.log ((k n : ℝ) * (p n : ℝ)) := by
          have h1 : (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ)) ≤ (k n : ℝ) * (p n : ℝ) := by
            calc (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ)) = ((n : ℝ) / 2) * (p n : ℝ) := by ring
              _ ≤ (k n : ℝ) * (p n : ℝ) := mul_le_mul_of_nonneg_right hk.1 hp_pos.le
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv] at h2
          linarith
        rw [uFun_def, uFun_def]
        have hdiv_le : Real.log 2 / |Real.log (1 - (p n : ℝ))| ≤ 1 :=
          (div_le_one habs_pos).mpr habs_ge
        calc Real.log ((n : ℝ) * (p n : ℝ)) / |Real.log (1 - (p n : ℝ))| - 1
            ≤ (Real.log ((n : ℝ) * (p n : ℝ)) - Real.log 2) / |Real.log (1 - (p n : ℝ))| := by
              rw [sub_div]; linarith
          _ ≤ Real.log ((k n : ℝ) * (p n : ℝ)) / |Real.log (1 - (p n : ℝ))| :=
              div_le_div_of_nonneg_right hlog_kp habs_pos.le
    classical
    have hH'_maxdeg : ∀ᶠ n : ℕ in Filter.atTop,
        ((H' n).maxDegree : ℝ) ≤ δ * ((k n : ℝ) * (1 - (p n : ℝ))) := by
      filter_upwards [hk_bounds] with n hk
      have hrhs_nn : 0 ≤ η * ((n : ℝ) * (1 - (p n : ℝ))) :=
        mul_nonneg hη.le (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (p n).2.2))
      have hmax_nat : (H' n).maxDegree ≤ ⌊η * ((n : ℝ) * (1 - (p n : ℝ)))⌋₊ := by
        refine (H' n).maxDegree_le_of_forall_degree_le _ fun w ↦ Nat.le_floor ?_
        have hcard : (H' n).degree w ≤ (H n).degree (f n w) := by
          rw [← (H' n).card_neighborFinset_eq_degree, ← (H n).card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn (f n) (fun w' hw' ↦ ?_)
            (Subtype.val_injective.comp (e n).injective).injOn
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw' ⊢
          exact hw'
        have hw_deg : ((H n).degree (f n w) : ℝ) ≤ η * ((n : ℝ) * (1 - (p n : ℝ))) :=
          (Finset.mem_filter.mp (e n w).2).2
        exact (Nat.cast_le.mpr hcard).trans hw_deg
      have hsup_le : ((H' n).maxDegree : ℝ) ≤ η * ((n : ℝ) * (1 - (p n : ℝ))) :=
        (Nat.cast_le.mpr hmax_nat).trans (Nat.floor_le hrhs_nn)
      calc ((H' n).maxDegree : ℝ)
          ≤ η * ((n : ℝ) * (1 - (p n : ℝ))) := hsup_le
        _ = δ * (((n : ℝ) / 2) * (1 - (p n : ℝ))) := by dsimp only [η]; ring
        _ ≤ δ * ((k n : ℝ) * (1 - (p n : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hk.1 (sub_nonneg.mpr (p n).2.2)) hδ.le
    have hcomp_lim := hmaxdeg hk_atTop hk_np hp_lt1_ev hp_lim hu_k_lim hH'_maxdeg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp_lim
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hrem_small, hk_bounds,
      hk_np.eventually_ge_atTop 1, hu_lim.eventually_gt_atTop 0, hp_lt1_ev]
      with n hn1 hrem hk hkp_ge1 hu_pos hp_lt1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := by
      have hmul : (k n : ℝ) * (p n : ℝ) ≤ (k n : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (unitInterval.le_one (p n)) (Nat.cast_nonneg (k n))
      linarith
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by linarith
    have hk_nn : (0 : ℝ) ≤ (k n : ℝ) := Nat.cast_nonneg _
    have hp_pos : 0 < (p n : ℝ) := by nlinarith
    have habs_pos : 0 < |Real.log (1 - (p n : ℝ))| :=
      abs_pos.mpr (Real.log_neg (sub_pos.mpr hp_lt1) (sub_lt_self 1 hp_pos)).ne
    have hlog_kp_nn : 0 ≤ Real.log ((k n : ℝ) * (p n : ℝ)) := Real.log_nonneg hkp_ge1
    have hlog_kp_le : Real.log ((k n : ℝ) * (p n : ℝ)) ≤ Real.log ((n : ℝ) * (p n : ℝ)) :=
      Real.log_le_log (by linarith)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) hp_pos.le)
    have hu_k_le : uFun (k n) (p n) (p n) ≤ uFun n (p n) (p n) := by
      rw [uFun_def, uFun_def]
      exact div_le_div_of_nonneg_right hlog_kp_le habs_pos.le
    let A : Set (SimpleGraph (Fin (k n))) :=
      {G' : SimpleGraph (Fin (k n)) |
        (1 + (3 / 4 : ℝ) * ε) * uFun (k n) (p n) (p n) ≤ ((G' \ H' n).dominationNumber : ℝ)}
    have hsub : {G : SimpleGraph (Fin n) |
        (1 + ε) * uFun n (p n) (p n) ≤ ((G \ H n).dominationNumber : ℝ)} ⊆
        (SimpleGraph.comap (f n)) ⁻¹' A := by
      intro G hG
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A] at hG ⊢
      have hdom_cast : ((G \ H n).dominationNumber : ℝ) ≤
          ((G.comap (f n) \ H' n).dominationNumber : ℝ) + ((Finset.univ \ Q n).card : ℝ) := by
        exact_mod_cast sdiff_dominationNumber_le_comap_add G (H n) (Q n) (e n)
      have h1 : (1 + (3 / 4 : ℝ) * ε) * uFun n (p n) (p n) ≤
          ((G.comap (f n) \ H' n).dominationNumber : ℝ) := by linarith
      have h2 : (1 + (3 / 4 : ℝ) * ε) * uFun (k n) (p n) (p n) ≤
          (1 + (3 / 4 : ℝ) * ε) * uFun n (p n) (p n) :=
        mul_le_mul_of_nonneg_left hu_k_le (by positivity)
      exact h2.trans h1
    have hmap : (G(Fin n, p n)).map (SimpleGraph.comap (f n)) = G(Fin (k n), p n) :=
      SimpleGraph.map_comap_binomialRandom (Subtype.val_injective.comp (e n).injective) (p n)
    calc (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          (1 + ε) * uFun n (p n) (p n) ≤ ((G \ H n).dominationNumber : ℝ)}
        ≤ (G(Fin n, p n)).real ((SimpleGraph.comap (f n)) ⁻¹' A) := measureReal_mono hsub
      _ = ((G(Fin n, p n)).map (SimpleGraph.comap (f n))).real A := by
          rw [map_measureReal_apply (SimpleGraph.measurable_comap (f n))
            (Set.toFinite A).measurableSet]
      _ = (G(Fin (k n), p n)).real A := by rw [hmap]

/-- **Repaired Theorem 1 of Ganesan (`arXiv:2301.05386`, Section 2, )**:
suppose `p : ℕ → unitInterval` satisfies `n * p(n) → ∞`, `p(n) ≤ 1 - 1 / n ^ 3` eventually,
`p(n) → p₀ ∈ [0, 1]`, and `uFun n (p n) (p n) → ∞`, and let `H(n)` be a deterministic graph
sequence on `Fin n` satisfying either `Δ(H n) / (n * (1 - p(n))) → 0` or
`|E(H n)| / (n * uFun n (p n) * (1 - p(n))) → 0`. Then
`((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n)` converges to `1` in probability under
`G(Fin n, p n)`. -/
theorem theorem1_repaired {p : ℕ → unitInterval} {H : ∀ n, SimpleGraph (Fin n)}
    [∀ n, DecidableRel (H n).Adj] {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3)
    (hp_lim : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds p₀))
    (hu_lim : Filter.Tendsto (fun n : ℕ ↦ uFun n (p n) (p n)) Filter.atTop Filter.atTop)
    (hH :
      Filter.Tendsto
        (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / ((n : ℝ) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0) ∨
      Filter.Tendsto
        (fun n : ℕ ↦
          ((H n).edgeFinset.card : ℝ) / ((n : ℝ) * uFun n (p n) (p n) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ε ≤ |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1|})
      Filter.atTop (nhds 0) := by
  have hlow := tendsto_lower_deviation_zero H hnp hp_ub hu_lim hε
  have hup := tendsto_upper_deviation_zero H hp₀0 hp₀1 hnp hp_ub hp_lim hu_lim hH hε
  have hsum : Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ((G \ H n).dominationNumber : ℝ) ≤ (1 - ε) * uFun n (p n) (p n)} +
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (1 + ε) * uFun n (p n) (p n) ≤ ((G \ H n).dominationNumber : ℝ)})
      Filter.atTop (nhds 0) := by
    simpa using hlow.add hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hu_lim.eventually_gt_atTop 0] with n hu_pos
  have hsub : {G : SimpleGraph (Fin n) |
      ε ≤ |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1|} ⊆
      {G : SimpleGraph (Fin n) |
        ((G \ H n).dominationNumber : ℝ) ≤ (1 - ε) * uFun n (p n) (p n)} ∪
      {G : SimpleGraph (Fin n) |
        (1 + ε) * uFun n (p n) (p n) ≤ ((G \ H n).dominationNumber : ℝ)} := by
    intro G hG
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hG ⊢
    have hmul : ε * uFun n (p n) (p n) ≤
        |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| * uFun n (p n) (p n) :=
      mul_le_mul_of_nonneg_right hG hu_pos.le
    have habs :
        |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| * uFun n (p n) (p n) =
          |((G \ H n).dominationNumber : ℝ) - uFun n (p n) (p n)| := by
      calc |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| * uFun n (p n) (p n)
          = |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1| *
              |uFun n (p n) (p n)| := by rw [abs_of_pos hu_pos]
        _ = |(((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1) *
              uFun n (p n) (p n)| := (abs_mul _ _).symm
        _ = |((G \ H n).dominationNumber : ℝ) - uFun n (p n) (p n)| := by
              rw [sub_mul, div_mul_cancel₀ _ hu_pos.ne', one_mul]
    have h1 : ε * uFun n (p n) (p n) ≤ |((G \ H n).dominationNumber : ℝ) - uFun n (p n) (p n)| := by
      linarith
    rcases le_abs.mp h1 with hpos | hneg
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Corollary of Theorem 1 for `0 ≤ p₀ < 1` (`arXiv:2301.05386`, Section 2, )**:
when `p(n) → p₀ < 1` and `n * p(n) → ∞`, the scale `uFun n (p n) (p n)` diverges automatically, so
`((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n)` converges to `1` in probability under
`G(Fin n, p n)` whenever `Δ(H n) / (n * (1 - p(n))) → 0` or
`|E(H n)| / (n * uFun n (p n) * (1 - p(n))) → 0`. -/
theorem theorem1_of_lt_one {p : ℕ → unitInterval} {H : ∀ n, SimpleGraph (Fin n)}
    [∀ n, DecidableRel (H n).Adj] {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (hnp : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop Filter.atTop)
    (hp_ub : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 3)
    (hp_lim : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ)) Filter.atTop (nhds p₀))
    (hH :
      Filter.Tendsto
        (fun n : ℕ ↦ ((H n).maxDegree : ℝ) / ((n : ℝ) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0) ∨
      Filter.Tendsto
        (fun n : ℕ ↦
          ((H n).edgeFinset.card : ℝ) / ((n : ℝ) * uFun n (p n) (p n) * (1 - (p n : ℝ))))
        Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        ε ≤ |((G \ H n).dominationNumber : ℝ) / uFun n (p n) (p n) - 1|})
      Filter.atTop (nhds 0) := by
  have hu_lim : Filter.Tendsto (fun n : ℕ ↦ uFun n (p n) (p n)) Filter.atTop Filter.atTop := by
    let p_hi : ℝ := (1 + p₀) / 2
    have hp_hi_lt1 : p_hi < 1 := by dsimp only [p_hi]; linarith
    have hp_hi_sub : 0 < p_hi - p₀ := by dsimp only [p_hi]; linarith
    have h1phi : 0 < 1 - p_hi := sub_pos.mpr hp_hi_lt1
    let L_hi : ℝ := |Real.log (1 - p_hi)|
    have hL_hi_pos : 0 < L_hi :=
      abs_pos.mpr
        (Real.log_neg h1phi (by linarith [show 0 < p_hi by dsimp only [p_hi]; linarith])).ne
    have hlog_lim : Filter.Tendsto
        (fun n : ℕ ↦ Real.log ((n : ℝ) * (p n : ℝ)) / L_hi) Filter.atTop Filter.atTop :=
      (Real.tendsto_log_atTop.comp hnp).atTop_div_const hL_hi_pos
    refine Filter.tendsto_atTop_mono' _ ?_ hlog_lim
    filter_upwards [hnp.eventually_ge_atTop 1,
      hp_lim.eventually (Metric.ball_mem_nhds p₀ hp_hi_sub)]
      with n hnp_ge1 hp_ball
    rw [Real.dist_eq, abs_lt] at hp_ball
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp_pos : 0 < (p n : ℝ) := by nlinarith
    have hp_le : (p n : ℝ) ≤ p_hi := by linarith [hp_ball.2]
    have h1p_pos : 0 < 1 - (p n : ℝ) := by linarith
    have habs_p : |Real.log (1 - (p n : ℝ))| = -Real.log (1 - (p n : ℝ)) :=
      abs_of_neg (Real.log_neg h1p_pos (sub_lt_self 1 hp_pos))
    have habs_le : |Real.log (1 - (p n : ℝ))| ≤ L_hi := by
      dsimp only [L_hi]
      rw [habs_p, abs_of_neg (Real.log_neg h1phi
        (by linarith [show 0 < p_hi by dsimp only [p_hi]; linarith]))]
      linarith [Real.log_le_log h1phi (by linarith : 1 - p_hi ≤ 1 - (p n : ℝ))]
    have habs_pos : 0 < |Real.log (1 - (p n : ℝ))| :=
      abs_pos.mpr (Real.log_neg h1p_pos (sub_lt_self 1 hp_pos)).ne
    rw [uFun_def]
    exact div_le_div_of_nonneg_left (Real.log_nonneg hnp_ge1) habs_pos habs_le
  exact theorem1_repaired hp₀0 hp₀1.le hnp hp_ub hp_lim hu_lim hH hε

end MainTheoremProof

end Papers.arxiv_2301_05386
