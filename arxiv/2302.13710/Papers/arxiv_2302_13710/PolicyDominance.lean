module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Shuai Ma, "Global Algorithms for
   Mean-Variance Optimization in Markov Decision Processes", arXiv:2302.13710 (v1),
   https://arxiv.org/abs/2302.13710. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13710.MeanVarianceMDP

/-!
# Policy Dominance, Fixed-Point Iteration, and Variance Limit (Xia–Ma, arXiv:2302.13710)

Formalization of policy dominance rules, fixed-point iteration monotonicity and termination,
suboptimal fixed-point traps, and large-`β` variance minimization from Section 3 (Lemmas 3–4,
Remarks 3–4) of Li Xia and Shuai Ma, *"Global Algorithms for Mean-Variance Optimization in Markov
Decision Processes"* (`arXiv:2302.13710`, `Global_MV_MDP_v12.tex`).

## Main declarations

* **Square-area policy dominance**:
  `Papers.arxiv_2302_13710.mvGenObj_le_of_mvPseudoGenObj_le_of_abs_le`,
  `Papers.arxiv_2302_13710.mvGenObj_le_of_mvPseudoGenObj_le`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvPseudoObj_le_of_abs_le`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvPseudoObj_le`,
  `Papers.arxiv_2302_13710.mvGenObj_lt_of_mvPseudoGenObj_le_of_abs_lt`,
  `Papers.arxiv_2302_13710.mvGenObj_lt_of_mvPseudoGenObj_le_of_pos`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_mvPseudoObj_le_of_abs_lt`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_mvPseudoObj_le`,
  `Papers.arxiv_2302_13710.mvGenObj_le_of_optimal_mvPseudoGenObj`,
  `Papers.arxiv_2302_13710.mvObj_le_of_optimal_mvPseudoObj`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_optimal_mvPseudoObj`,
  `Papers.arxiv_2302_13710.mvVar_le_of_optimal_mvPseudoGenObj`,
  `Papers.arxiv_2302_13710.mvVar_lt_of_optimal_mvPseudoGenObj`,
  `Papers.arxiv_2302_13710.mvObj_optimalAvgGreedyRule_le`.
* **Half-plane / slope-`β` policy dominance**:
  `Papers.arxiv_2302_13710.mvGenObj_le_of_mvMean_le_sub_div`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvMean_le_sub_mul_mvVar`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvMean_mem_Iic`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_mvMean_lt_sub_mul_mvVar`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_mvMean_le_sub_mul_mvVar_of_pos`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvVar_add_div_le`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_mvVar_add_div_lt`,
  `Papers.arxiv_2302_13710.mvObj_le_iff_mvVar_add_div_le`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvMean_mem_Ici_and_mvVar_mem_Ici`,
  `Papers.arxiv_2302_13710.mvObj_le_iff_mem_dominatedHalfPlane`.
* **Fixed-point iteration `y_{l+1} = μ^{d̃*(y_l)}` (`Remark 3`)**:
  `Papers.arxiv_2302_13710.mvPseudoGreedySolver`,
  `Papers.arxiv_2302_13710.mvFixedPointStep`,
  `Papers.arxiv_2302_13710.mvFixedPointSeq`,
  `Papers.arxiv_2302_13710.mvObj_le_mvPseudoOptVal_of_eq`,
  `Papers.arxiv_2302_13710.mvObj_fixedPointSeq_le_mvPseudoOptVal`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_fixedPointSeq_succ_le_mvObj`,
  `Papers.arxiv_2302_13710.mvObj_fixedPointSeq_succ_le`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_fixedPointSeq_succ_le`,
  `Papers.arxiv_2302_13710.antitone_mvObj_fixedPointSeq`,
  `Papers.arxiv_2302_13710.antitone_mvPseudoOptVal_fixedPointSeq`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_fixedPointSeq_succ_lt`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_eq_mvObj_of_fixedPoint`,
  `Papers.arxiv_2302_13710.mvFixedPointSeq_eq_of_fixed`,
  `Papers.arxiv_2302_13710.exists_mvFixedPointSeq_fixed_le_card_image`,
  `Papers.arxiv_2302_13710.exists_mvFixedPointSeq_fixed_le_card`,
  `Papers.arxiv_2302_13710.exists_mvFixedPointSeq_greedy_fixed`.
* **Large-`β` pure variance approximation (`Remark 4`)**:
  `Papers.arxiv_2302_13710.exists_mvVar_eq_min_of_large_beta`,
  `Papers.arxiv_2302_13710.exists_mvVar_eq_min_and_mvMean_ge_of_large_beta`,
  `Papers.arxiv_2302_13710.tendsto_mvOptVal_div_atTop`.
* **Concrete `[Nontrivial]` `Fin 2 × Bool` sharpness and trap witnesses**:
  `Papers.arxiv_2302_13710.negMvMDP_lemma4_sharpness_of_neg_beta`,
  `Papers.arxiv_2302_13710.negMvMDP_lemma4_sharpness_of_zero_weight`,
  `Papers.arxiv_2302_13710.posMvMDP_lemma4_sharpness_of_neg_beta`,
  `Papers.arxiv_2302_13710.posMvMDP_lemma4_sharpness_of_zero_weight`,
  `Papers.arxiv_2302_13710.posMvMDP_lemma4_part2_sharpness`,
  `Papers.arxiv_2302_13710.localOptTrapReward`,
  `Papers.arxiv_2302_13710.localOptTrap_witness`,
  `Papers.arxiv_2302_13710.localOptTrap_greedy_witness`.

## Source correspondence

Corresponds to `Global_MV_MDP_v12.tex`:

* `\label{lemma3}` and `\label{eq_worseq}` (lines 670–729):
  `Papers.arxiv_2302_13710.mvGenObj_le_of_mvPseudoGenObj_le`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvPseudoObj_le`,
  `Papers.arxiv_2302_13710.mvObj_le_of_optimal_mvPseudoObj`,
  `Papers.arxiv_2302_13710.mvObj_lt_of_mvPseudoObj_le`,
  `Papers.arxiv_2302_13710.mvGenObj_lt_of_mvPseudoGenObj_le_of_pos`.
* `Remark 3` and `\label{eq_fixedpoint}` (lines 643–645, 875–884):
  `Papers.arxiv_2302_13710.mvFixedPointStep`,
  `Papers.arxiv_2302_13710.mvFixedPointSeq`,
  `Papers.arxiv_2302_13710.mvObj_fixedPointSeq_succ_le`,
  `Papers.arxiv_2302_13710.mvPseudoOptVal_fixedPointSeq_succ_lt`,
  `Papers.arxiv_2302_13710.exists_mvFixedPointSeq_fixed_le_card_image`,
  `Papers.arxiv_2302_13710.exists_mvFixedPointSeq_fixed_le_card`,
  `Papers.arxiv_2302_13710.exists_mvFixedPointSeq_greedy_fixed`,
  `Papers.arxiv_2302_13710.localOptTrap_witness`.
* `\label{lemma4}` and `\label{eq_Ydeleting}` (lines 911–941):
  `Papers.arxiv_2302_13710.mvObj_le_of_mvMean_le_sub_mul_mvVar`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvMean_mem_Iic`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvVar_add_div_le`,
  `Papers.arxiv_2302_13710.mvObj_le_of_mvMean_mem_Ici_and_mvVar_mem_Ici`,
  `Papers.arxiv_2302_13710.mvObj_le_iff_mem_dominatedHalfPlane`,
  `Papers.arxiv_2302_13710.negMvMDP_lemma4_sharpness_of_neg_beta`,
  `Papers.arxiv_2302_13710.posMvMDP_lemma4_sharpness_of_neg_beta`.
* `Remark 4` (lines 944–954):
  `Papers.arxiv_2302_13710.mvVar_le_of_optimal_mvPseudoGenObj`,
  `Papers.arxiv_2302_13710.exists_mvVar_eq_min_of_large_beta`,
  `Papers.arxiv_2302_13710.tendsto_mvOptVal_div_atTop`.

## Scope and precision notes

* **Implicit `β ≥ 0` and `0 < β` in `\label{lemma4}` (lines 911–920):** the source relies on
  the standing assumption `0 ≤ β` and `w = 1` from `\label{section_model}`. Part (1) fails
  when `β < 0` or `w = 0`, and Part (2) divides by `β` and fails at `β = 0` (under totalized
  division `x / 0 = 0`) as well as for `β < 0`, so we require `0 ≤ β` (and `0 < w`) for Part (1)
  and `0 < β` for Part (2), with explicit `Fin 2 × Bool` counterexamples. Moreover, the lower
  bound `μ^{d̃*} - β σ^{d̃*} ≤ μ^d` in Part (2) is geometrically redundant (marking the partition
  boundary with Part (1)), so we expose both the sharp minimal hypothesis theorem and the exact
  half-plane partition characterization.
* **Strict dominance at `β = 0` in `\label{lemma3}` (lines 709–711):** when `w = 1`, strict
  dominance over `(y - |y - μ^{d̃*}|, y + |y - μ^{d̃*}|)` holds for all `0 ≤ β` (including
  `β = 0`), whereas for general `w` (e.g. `w = 0`) strict dominance requires `0 < β`.
* **Fixed-point convergence to suboptimal solutions in `Remark 3` (lines 875–884):** for `0 < β`,
  the fixed-point sequence terminates in at most `|(mvMean hU r) '' univ|` steps at a fixed
  point of `\label{eq_fixedpoint}`, which can be strictly suboptimal (`localOptTrap_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2302_13710

open Filter Finset Matrix ProbabilityTheory
open scoped Topology

/-! ### 1. Square-Area Policy Dominance -/

section SquareAreaDominance

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma abs_sub_le_abs_sub_iff_mem_Icc (y a x : ℝ) :
    |x - y| ≤ |y - a| ↔ x ∈ Set.Icc (y - |y - a|) (y + |y - a|) := by
  rw [abs_sub_le_iff, Set.mem_Icc]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma abs_sub_lt_abs_sub_iff_mem_Ioo (y a x : ℝ) :
    |x - y| < |y - a| ↔ x ∈ Set.Ioo (y - |y - a|) (y + |y - a|) := by
  rw [abs_sub_lt_iff, Set.mem_Ioo]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma sq_sub_le_sq_sub_of_abs_le {y a x : ℝ} (habs : |x - y| ≤ |a - y|) :
    (y - x) ^ 2 ≤ (y - a) ^ 2 := by
  rw [← sq_abs (y - x), ← sq_abs (y - a), abs_sub_comm y x, abs_sub_comm y a]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma sq_sub_lt_sq_sub_of_abs_lt {y a x : ℝ} (habs : |x - y| < |a - y|) :
    (y - x) ^ 2 < (y - a) ^ 2 := by
  rw [← sq_abs (y - x), ← sq_abs (y - a), abs_sub_comm y x, abs_sub_comm y a]
  exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num : 2 ≠ 0)

/-- **Square-area policy dominance (`|·|` form, general `(β, w)`):** for `0 ≤ β`, if `dtilde`
beats `d` in the auxiliary problem `M(y)` and `|μ^d - y| ≤ |μ^{dtilde} - y|`, then `dtilde`
beats `d` in `mvGenObj`. -/
theorem mvGenObj_le_of_mvPseudoGenObj_le_of_abs_le {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) (y : ℝ)
    {dtilde d : S → A}
    (hpseudo : mvPseudoGenObj hU β w r dtilde y ≤ mvPseudoGenObj hU β w r d y)
    (habs : |mvMean hU r d - y| ≤ |mvMean hU r dtilde - y|) :
    mvGenObj hU β w r dtilde ≤ mvGenObj hU β w r d := by
  rw [mvPseudoGenObj_eq, mvPseudoGenObj_eq] at hpseudo
  have hsq : (y - mvMean hU r d) ^ 2 ≤ (y - mvMean hU r dtilde) ^ 2 :=
    sq_sub_le_sq_sub_of_abs_le habs
  linarith [mul_le_mul_of_nonneg_left hsq hβ]

/-- **Square-area policy dominance (interval form, general `(β, w)`):** for `0 ≤ β`, if
`dtilde` beats `d` in `M(y)` and `μ^d ∈ [y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|]`, then
`mvGenObj hU β w r dtilde ≤ mvGenObj hU β w r d`. -/
theorem mvGenObj_le_of_mvPseudoGenObj_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) (y : ℝ) {dtilde d : S → A}
    (hpseudo : mvPseudoGenObj hU β w r dtilde y ≤ mvPseudoGenObj hU β w r d y)
    (hmean : mvMean hU r d ∈
      Set.Icc (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvGenObj hU β w r dtilde ≤ mvGenObj hU β w r d := by
  have habs : |mvMean hU r d - y| ≤ |mvMean hU r dtilde - y| := by
    rw [abs_sub_comm (mvMean hU r dtilde) y]
    exact (abs_sub_le_abs_sub_iff_mem_Icc y (mvMean hU r dtilde) (mvMean hU r d)).mpr hmean
  exact mvGenObj_le_of_mvPseudoGenObj_le_of_abs_le hU hβ w r y hpseudo habs

/-- **Square-area policy dominance (`|·|` form, `w = 1`):** for `0 ≤ β`, if `dtilde` beats `d`
in `mvPseudoObj` at `y` and `|μ^d - y| ≤ |μ^{dtilde} - y|`, then `mvObj hU β r dtilde ≤
mvObj hU β r d`. -/
theorem mvObj_le_of_mvPseudoObj_le_of_abs_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {dtilde d : S → A}
    (hpseudo : mvPseudoObj hU β r dtilde y ≤ mvPseudoObj hU β r d y)
    (habs : |mvMean hU r d - y| ≤ |mvMean hU r dtilde - y|) :
    mvObj hU β r dtilde ≤ mvObj hU β r d :=
  mvGenObj_le_of_mvPseudoGenObj_le_of_abs_le hU hβ 1 r y hpseudo habs

/-- **Square-area policy dominance (`w = 1`):** for `0 ≤ β`, if `dtilde` beats `d` in
`mvPseudoObj` at `y` and `μ^d ∈ [y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|]`, then
`mvObj hU β r dtilde ≤ mvObj hU β r d`. -/
theorem mvObj_le_of_mvPseudoObj_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {dtilde d : S → A}
    (hpseudo : mvPseudoObj hU β r dtilde y ≤ mvPseudoObj hU β r d y)
    (hmean : mvMean hU r d ∈
      Set.Icc (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvObj hU β r dtilde ≤ mvObj hU β r d :=
  mvGenObj_le_of_mvPseudoGenObj_le hU hβ 1 r y hpseudo hmean

/-- **Strict square-area policy dominance (`|·|` form, `0 < β`, general `w`):** when `0 < β`
and `|μ^d - y| < |μ^{dtilde} - y|`, auxiliary dominance implies strict `mvGenObj` dominance. -/
theorem mvGenObj_lt_of_mvPseudoGenObj_le_of_abs_lt {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 < β) (w : ℝ) (r : S → A → ℝ) (y : ℝ)
    {dtilde d : S → A}
    (hpseudo : mvPseudoGenObj hU β w r dtilde y ≤ mvPseudoGenObj hU β w r d y)
    (habs : |mvMean hU r d - y| < |mvMean hU r dtilde - y|) :
    mvGenObj hU β w r dtilde < mvGenObj hU β w r d := by
  rw [mvPseudoGenObj_eq, mvPseudoGenObj_eq] at hpseudo
  have hsq : (y - mvMean hU r d) ^ 2 < (y - mvMean hU r dtilde) ^ 2 :=
    sq_sub_lt_sq_sub_of_abs_lt habs
  linarith [mul_lt_mul_of_pos_left hsq hβ]

/-- **Strict square-area policy dominance (open interval, `0 < β`, general `w`):** when `0 < β`
and `μ^d ∈ (y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|)`, auxiliary dominance implies strict
`mvGenObj` dominance. -/
theorem mvGenObj_lt_of_mvPseudoGenObj_le_of_pos {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (w : ℝ) (r : S → A → ℝ) (y : ℝ) {dtilde d : S → A}
    (hpseudo : mvPseudoGenObj hU β w r dtilde y ≤ mvPseudoGenObj hU β w r d y)
    (hmean : mvMean hU r d ∈
      Set.Ioo (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvGenObj hU β w r dtilde < mvGenObj hU β w r d := by
  have habs : |mvMean hU r d - y| < |mvMean hU r dtilde - y| := by
    rw [abs_sub_comm (mvMean hU r dtilde) y]
    exact (abs_sub_lt_abs_sub_iff_mem_Ioo y (mvMean hU r dtilde) (mvMean hU r d)).mpr hmean
  exact mvGenObj_lt_of_mvPseudoGenObj_le_of_abs_lt hU hβ w r y hpseudo habs

/-- **Strict square-area policy dominance (`|·|` form, `w = 1`, `0 ≤ β`):** for any `0 ≤ β`,
if `dtilde` beats `d` in `mvPseudoObj` at `y` and `|μ^d - y| < |μ^{dtilde} - y|`, then
`mvObj hU β r dtilde < mvObj hU β r d`. -/
theorem mvObj_lt_of_mvPseudoObj_le_of_abs_lt {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {dtilde d : S → A}
    (hpseudo : mvPseudoObj hU β r dtilde y ≤ mvPseudoObj hU β r d y)
    (habs : |mvMean hU r d - y| < |mvMean hU r dtilde - y|) :
    mvObj hU β r dtilde < mvObj hU β r d := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · rw [mvPseudoObj_eq, mvPseudoObj_eq, zero_mul, zero_mul, add_zero, add_zero] at hpseudo
    have hne : mvMean hU r d ≠ mvMean hU r dtilde := fun h ↦ by
      rw [h] at habs; exact lt_irrefl _ habs
    have hobj_ne : mvObj hU 0 r dtilde ≠ mvObj hU 0 r d := by
      rw [mvObj_eq_sub, mvObj_eq_sub, zero_mul, zero_mul, zero_sub, zero_sub]
      intro h
      exact hne (neg_inj.mp h).symm
    exact lt_of_le_of_ne hpseudo hobj_ne
  · exact mvGenObj_lt_of_mvPseudoGenObj_le_of_abs_lt hU hβpos 1 r y hpseudo habs

/-- **Strict square-area policy dominance (`w = 1`, `0 ≤ β`):** for any `0 ≤ β`, if `dtilde`
beats `d` in `mvPseudoObj` at `y` and `μ^d ∈ (y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|)`,
then `mvObj hU β r dtilde < mvObj hU β r d`. -/
theorem mvObj_lt_of_mvPseudoObj_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {dtilde d : S → A}
    (hpseudo : mvPseudoObj hU β r dtilde y ≤ mvPseudoObj hU β r d y)
    (hmean : mvMean hU r d ∈
      Set.Ioo (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvObj hU β r dtilde < mvObj hU β r d := by
  have habs : |mvMean hU r d - y| < |mvMean hU r dtilde - y| := by
    rw [abs_sub_comm (mvMean hU r dtilde) y]
    exact (abs_sub_lt_abs_sub_iff_mem_Ioo y (mvMean hU r dtilde) (mvMean hU r d)).mpr hmean
  exact mvObj_lt_of_mvPseudoObj_le_of_abs_lt hU hβ r y hpseudo habs

end SquareAreaDominance

section OptimalSquareAreaDominance

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Optimal auxiliary policy dominance (general `(β, w)`):** for `0 ≤ β`, any optimal policy
`dtilde` of `M(y)` dominates every policy `d` with
`μ^d ∈ [y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|]`. -/
theorem mvGenObj_le_of_optimal_mvPseudoGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (w : ℝ) (r : S → A → ℝ) (y : ℝ) {dtilde : S → A}
    (hdtilde : mvPseudoGenObj hU β w r dtilde y = mvPseudoGenOptVal hU β w r y) (d : S → A)
    (hmean : mvMean hU r d ∈
      Set.Icc (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvGenObj hU β w r dtilde ≤ mvGenObj hU β w r d :=
  mvGenObj_le_of_mvPseudoGenObj_le hU hβ w r y
    (hdtilde.symm ▸ mvPseudoGenOptVal_le hU β w r d y) hmean

/-- **Optimal auxiliary policy dominance (`w = 1`):** for `0 ≤ β`, any optimal policy `dtilde`
of `M(y)` dominates every policy `d` with `μ^d ∈ [y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|]`.
-/
theorem mvObj_le_of_optimal_mvPseudoObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {dtilde : S → A}
    (hdtilde : mvPseudoObj hU β r dtilde y = mvPseudoOptVal hU β r y) (d : S → A)
    (hmean : mvMean hU r d ∈
      Set.Icc (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvObj hU β r dtilde ≤ mvObj hU β r d :=
  mvGenObj_le_of_optimal_mvPseudoGenObj hU hβ 1 r y hdtilde d hmean

/-- **Strict optimal auxiliary policy dominance (`w = 1`):** for `0 ≤ β`, any optimal policy
`dtilde` of `M(y)` strictly dominates every `d` with
`μ^d ∈ (y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|)`. -/
theorem mvObj_lt_of_optimal_mvPseudoObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {dtilde : S → A}
    (hdtilde : mvPseudoObj hU β r dtilde y = mvPseudoOptVal hU β r y) (d : S → A)
    (hmean : mvMean hU r d ∈
      Set.Ioo (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvObj hU β r dtilde < mvObj hU β r d :=
  mvObj_lt_of_mvPseudoObj_le hU hβ r y (hdtilde.symm ▸ mvPseudoOptVal_le hU β r d y) hmean

/-- **Pure-variance dominance (`β = 1, w = 0`):** any optimal policy `dtilde` of the
pseudo-variance problem (`β = 1, w = 0`) has variance at most `mvVar hU r d` for every `d`
with `μ^d ∈ [y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|]`. -/
theorem mvVar_le_of_optimal_mvPseudoGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) {dtilde : S → A}
    (hdtilde : mvPseudoGenObj hU 1 0 r dtilde y = mvPseudoGenOptVal hU 1 0 r y) (d : S → A)
    (hmean : mvMean hU r d ∈
      Set.Icc (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvVar hU r dtilde ≤ mvVar hU r d := by
  simpa only [mvGenObj_zero_right] using
    mvGenObj_le_of_optimal_mvPseudoGenObj hU zero_le_one 0 r y hdtilde d hmean

/-- **Strict pure-variance dominance (`β = 1, w = 0`):** any optimal policy `dtilde` of the
pseudo-variance problem (`β = 1, w = 0`) has strictly smaller variance than every `d` with
`μ^d ∈ (y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|)`. -/
theorem mvVar_lt_of_optimal_mvPseudoGenObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) (y : ℝ) {dtilde : S → A}
    (hdtilde : mvPseudoGenObj hU 1 0 r dtilde y = mvPseudoGenOptVal hU 1 0 r y) (d : S → A)
    (hmean : mvMean hU r d ∈
      Set.Ioo (y - |y - mvMean hU r dtilde|) (y + |y - mvMean hU r dtilde|)) :
    mvVar hU r dtilde < mvVar hU r d := by
  simpa only [mvGenObj_zero_right] using
    mvGenObj_lt_of_mvPseudoGenObj_le_of_pos hU zero_lt_one 0 r y
      (hdtilde.symm ▸ mvPseudoGenOptVal_le hU 1 0 r d y) hmean

/-- **Greedy-rule square-area policy dominance:** for `0 ≤ β`,
`optimalAvgGreedyRule hU (mvAuxCost β 1 r y)` dominates every policy `d` whose mean lies in
`[y - |y - μ^{dtilde}|, y + |y - μ^{dtilde}|]`. -/
theorem mvObj_optimalAvgGreedyRule_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) (d : S → A)
    (hmean : mvMean hU r d ∈
      Set.Icc (y - |y - mvMean hU r (optimalAvgGreedyRule hU (mvAuxCost β 1 r y))|)
        (y + |y - mvMean hU r (optimalAvgGreedyRule hU (mvAuxCost β 1 r y))|)) :
    mvObj hU β r (optimalAvgGreedyRule hU (mvAuxCost β 1 r y)) ≤ mvObj hU β r d :=
  mvObj_le_of_optimal_mvPseudoObj hU hβ r y (mvPseudoOptVal_optimalAvgGreedyRule hU β r y) d hmean

end OptimalSquareAreaDominance

/-! ### 2. Half-Plane / Slope-`β` Policy Dominance -/

section HalfPlaneDominance

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Half-plane policy dominance (general `(β, w)` with `0 ≤ β, 0 < w`):** any policy `d`
with `μ^d ≤ μ^{dtilde} - β * σ^{dtilde} / w` satisfies `mvGenObj hU β w r dtilde ≤
mvGenObj hU β w r d`. -/
theorem mvGenObj_le_of_mvMean_le_sub_div {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (w : ℝ) (hw : 0 < w) (r : S → A → ℝ) (dtilde d : S → A)
    (hmean : mvMean hU r d ≤ mvMean hU r dtilde - β * mvVar hU r dtilde / w) :
    mvGenObj hU β w r dtilde ≤ mvGenObj hU β w r d := by
  have hw_le : w * mvMean hU r d ≤ w * mvMean hU r dtilde - β * mvVar hU r dtilde := by
    have hmul := mul_le_mul_of_nonneg_left hmean hw.le
    rwa [mul_sub, mul_div_cancel₀ _ hw.ne'] at hmul
  have hvar : 0 ≤ β * mvVar hU r d := mul_nonneg hβ (mvVar_nonneg hU r d)
  rw [mvGenObj_def, mvGenObj_def]
  linarith

/-- **Half-plane policy dominance, lower-mean region (`0 ≤ β`):** if
`μ^d ≤ μ^{dtilde} - β * σ^{dtilde}`, then `mvObj hU β r dtilde ≤ mvObj hU β r d`. -/
theorem mvObj_le_of_mvMean_le_sub_mul_mvVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (dtilde d : S → A)
    (hmean : mvMean hU r d ≤ mvMean hU r dtilde - β * mvVar hU r dtilde) :
    mvObj hU β r dtilde ≤ mvObj hU β r d :=
  mvGenObj_le_of_mvMean_le_sub_div hU hβ 1 one_pos r dtilde d (by simpa only [div_one] using hmean)

/-- **Half-plane policy dominance, lower-mean region (`Set.Iic` form, `0 ≤ β`):** if
`μ^d ∈ (-∞, μ^{dtilde} - β * σ^{dtilde}]`, then `mvObj hU β r dtilde ≤ mvObj hU β r d`. -/
theorem mvObj_le_of_mvMean_mem_Iic {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (dtilde d : S → A)
    (hmean : mvMean hU r d ∈ Set.Iic (mvMean hU r dtilde - β * mvVar hU r dtilde)) :
    mvObj hU β r dtilde ≤ mvObj hU β r d :=
  mvObj_le_of_mvMean_le_sub_mul_mvVar hU hβ r dtilde d hmean

/-- **Strict half-plane policy dominance (strict mean bound):** for `0 ≤ β`, if
`μ^d < μ^{dtilde} - β * σ^{dtilde}`, then `mvObj hU β r dtilde < mvObj hU β r d`. -/
theorem mvObj_lt_of_mvMean_lt_sub_mul_mvVar {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (dtilde d : S → A)
    (hmean : mvMean hU r d < mvMean hU r dtilde - β * mvVar hU r dtilde) :
    mvObj hU β r dtilde < mvObj hU β r d := by
  have hvar : 0 ≤ β * mvVar hU r d := mul_nonneg hβ (mvVar_nonneg hU r d)
  rw [mvObj_eq_sub, mvObj_eq_sub]
  linarith

/-- **Strict half-plane policy dominance (positive variance penalty):** if `0 < β * σ^d` and
`μ^d ≤ μ^{dtilde} - β * σ^{dtilde}`, then `mvObj hU β r dtilde < mvObj hU β r d`. -/
theorem mvObj_lt_of_mvMean_le_sub_mul_mvVar_of_pos {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (r : S → A → ℝ) (dtilde d : S → A) (hpos : 0 < β * mvVar hU r d)
    (hmean : mvMean hU r d ≤ mvMean hU r dtilde - β * mvVar hU r dtilde) :
    mvObj hU β r dtilde < mvObj hU β r d := by
  rw [mvObj_eq_sub, mvObj_eq_sub]
  linarith

/-- **Half-plane policy dominance, slope-`β` variance bound (`0 < β`):** if
`σ^{dtilde} + (μ^d - μ^{dtilde}) / β ≤ σ^d`, then `mvObj hU β r dtilde ≤ mvObj hU β r d`. -/
theorem mvObj_le_of_mvVar_add_div_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 < β) (r : S → A → ℝ) (dtilde d : S → A)
    (hvar : mvVar hU r dtilde + (mvMean hU r d - mvMean hU r dtilde) / β ≤ mvVar hU r d) :
    mvObj hU β r dtilde ≤ mvObj hU β r d := by
  have hmul := mul_le_mul_of_nonneg_left hvar hβ.le
  rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at hmul
  rw [mvObj_eq_sub, mvObj_eq_sub]
  linarith

/-- **Strict half-plane policy dominance, slope-`β` variance bound (`0 < β`):** if
`σ^{dtilde} + (μ^d - μ^{dtilde}) / β < σ^d`, then `mvObj hU β r dtilde < mvObj hU β r d`. -/
theorem mvObj_lt_of_mvVar_add_div_lt {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 < β) (r : S → A → ℝ) (dtilde d : S → A)
    (hvar : mvVar hU r dtilde + (mvMean hU r d - mvMean hU r dtilde) / β < mvVar hU r d) :
    mvObj hU β r dtilde < mvObj hU β r d := by
  have hmul := mul_lt_mul_of_pos_left hvar hβ
  rw [mul_add, mul_div_cancel₀ _ hβ.ne'] at hmul
  rw [mvObj_eq_sub, mvObj_eq_sub]
  linarith

/-- **Exact slope-`β` equivalence (`0 < β`):** `mvObj hU β r dtilde ≤ mvObj hU β r d` holds if
and only if `σ^{dtilde} + (μ^d - μ^{dtilde}) / β ≤ σ^d`. -/
theorem mvObj_le_iff_mvVar_add_div_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 < β) (r : S → A → ℝ) (dtilde d : S → A) :
    mvObj hU β r dtilde ≤ mvObj hU β r d ↔
      mvVar hU r dtilde + (mvMean hU r d - mvMean hU r dtilde) / β ≤ mvVar hU r d := by
  refine ⟨fun hobj ↦ ?_, mvObj_le_of_mvVar_add_div_le hU hβ r dtilde d⟩
  rw [mvObj_eq_sub, mvObj_eq_sub] at hobj
  refine le_of_mul_le_mul_left ?_ hβ
  rw [mul_add, mul_div_cancel₀ _ hβ.ne']
  linarith

/-- **Half-plane policy dominance, upper-mean region (`0 < β`):** verbatim `Set.Ici` form for
policies `d` satisfying `μ^d ∈ [μ^{dtilde} - β * σ^{dtilde}, +∞)` and
`σ^d ∈ [σ^{dtilde} + (μ^d - μ^{dtilde}) / β, +∞)`. -/
theorem mvObj_le_of_mvMean_mem_Ici_and_mvVar_mem_Ici {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ) (dtilde d : S → A)
    (hdom : mvMean hU r d ∈ Set.Ici (mvMean hU r dtilde - β * mvVar hU r dtilde) ∧
      mvVar hU r d ∈ Set.Ici (mvVar hU r dtilde + (mvMean hU r d - mvMean hU r dtilde) / β)) :
    mvObj hU β r dtilde ≤ mvObj hU β r d :=
  mvObj_le_of_mvVar_add_div_le hU hβ r dtilde d hdom.2

/-- **Half-plane dominance characterization (`0 < β`):** `mvObj hU β r dtilde ≤ mvObj hU β r d`
if and only if `(μ^d, σ^d)` belongs to the union of the lower-mean strip and the upper-mean
slope-`β` region. -/
theorem mvObj_le_iff_mem_dominatedHalfPlane {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 < β) (r : S → A → ℝ) (dtilde d : S → A) :
    mvObj hU β r dtilde ≤ mvObj hU β r d ↔
      mvMean hU r d ∈ Set.Iic (mvMean hU r dtilde - β * mvVar hU r dtilde) ∨
        (mvMean hU r d ∈ Set.Ici (mvMean hU r dtilde - β * mvVar hU r dtilde) ∧
          mvVar hU r d ∈
            Set.Ici (mvVar hU r dtilde + (mvMean hU r d - mvMean hU r dtilde) / β)) := by
  refine ⟨fun hobj ↦ ?_, fun hdom ↦ ?_⟩
  · rcases le_total (mvMean hU r d) (mvMean hU r dtilde - β * mvVar hU r dtilde) with hle | hge
    · exact Or.inl hle
    · exact Or.inr ⟨hge, (mvObj_le_iff_mvVar_add_div_le hU hβ r dtilde d).mp hobj⟩
  · rcases hdom with hle | hdom
    · exact mvObj_le_of_mvMean_le_sub_mul_mvVar hU hβ.le r dtilde d hle
    · exact mvObj_le_of_mvMean_mem_Ici_and_mvVar_mem_Ici hU hβ r dtilde d hdom

end HalfPlaneDominance

/-! ### 3. Fixed-Point Iteration `y_{l+1} = μ^{d̃*(y_l)}` -/

section FixedPointIteration

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- Canonical deterministic solver for the auxiliary MDP `M(y)` using
`ProbabilityTheory.optimalAvgGreedyRule`. -/
noncomputable def mvPseudoGreedySolver {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ) (y : ℝ) :
    {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y} :=
  ⟨optimalAvgGreedyRule hU (mvAuxCost β 1 r y), mvPseudoOptVal_optimalAvgGreedyRule hU β r y⟩

lemma mvPseudoGreedySolver_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) :
    mvPseudoGreedySolver hU β r = fun y ↦
      ⟨optimalAvgGreedyRule hU (mvAuxCost β 1 r y),
        mvPseudoOptVal_optimalAvgGreedyRule hU β r y⟩ := rfl

@[simp, grind =]
lemma mvPseudoGreedySolver_coe {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ) (y : ℝ) :
    (mvPseudoGreedySolver hU β r y).1 = optimalAvgGreedyRule hU (mvAuxCost β 1 r y) := rfl

/-- Single fixed-point update `y ↦ μ^{d̃*(y)}` driven by a deterministic optimal solver `solve`
for the auxiliary MDP `M(y)`. -/
noncomputable def mvFixedPointStep {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y : ℝ) : ℝ :=
  mvMean hU r (solve y).1

lemma mvFixedPointStep_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y}) :
    mvFixedPointStep hU β r solve = fun y ↦ mvMean hU r (solve y).1 := rfl

@[simp, grind =]
lemma mvFixedPointStep_apply {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y : ℝ) :
    mvFixedPointStep hU β r solve y = mvMean hU r (solve y).1 := rfl

/-- Fixed-point iteration sequence `y_{l+1} = μ^{d̃*(y_l)}` initialized at `y₀`. -/
noncomputable def mvFixedPointSeq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) : ℕ → ℝ
  | 0 => y₀
  | l + 1 => mvFixedPointStep hU β r solve (mvFixedPointSeq hU β r solve y₀ l)

lemma mvFixedPointSeq_def {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) :
    mvFixedPointSeq hU β r solve y₀ = fun l ↦
      Nat.rec y₀ (fun _ y ↦ mvFixedPointStep hU β r solve y) l := by
  funext l
  induction l with
  | zero => rfl
  | succ l ih => simp only [mvFixedPointSeq, ih]

@[simp, grind =]
lemma mvFixedPointSeq_zero {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) :
    mvFixedPointSeq hU β r solve y₀ 0 = y₀ := rfl

@[simp, grind =]
lemma mvFixedPointSeq_succ {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) (l : ℕ) :
    mvFixedPointSeq hU β r solve y₀ (l + 1) =
      mvFixedPointStep hU β r solve (mvFixedPointSeq hU β r solve y₀ l) := rfl

lemma mvFixedPointSeq_succ_eq_mvMean {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) (l : ℕ) :
    mvFixedPointSeq hU β r solve y₀ (l + 1) =
      mvMean hU r (solve (mvFixedPointSeq hU β r solve y₀ l)).1 := rfl

/-- Any optimal policy `d` of `M(y)` satisfies `mvObj hU β r d ≤ mvPseudoOptVal hU β r y` for
`0 ≤ β`. -/
theorem mvObj_le_mvPseudoOptVal_of_eq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ) (y : ℝ) {d : S → A}
    (hd : mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y) :
    mvObj hU β r d ≤ mvPseudoOptVal hU β r y := by
  rw [← hd, mvPseudoObj_eq]
  exact le_add_of_nonneg_right (mul_nonneg hβ (sq_nonneg _))

/-- Along `mvFixedPointSeq`, the true objective of `d_l = solve (y_l)` is bounded above by the
auxiliary optimal value `mvPseudoOptVal hU β r (y_l)` for `0 ≤ β`. -/
theorem mvObj_fixedPointSeq_le_mvPseudoOptVal {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 ≤ β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) (l : ℕ) :
    let y := mvFixedPointSeq hU β r solve y₀
    mvObj hU β r (solve (y l)).1 ≤ mvPseudoOptVal hU β r (y l) :=
  mvObj_le_mvPseudoOptVal_of_eq hU hβ r _ (solve _).2

/-- Along `mvFixedPointSeq`, `mvPseudoOptVal hU β r (y_{l+1}) ≤ mvObj hU β r (d_l)`. -/
theorem mvPseudoOptVal_fixedPointSeq_succ_le_mvObj {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) (l : ℕ) :
    let y := mvFixedPointSeq hU β r solve y₀
    mvPseudoOptVal hU β r (y (l + 1)) ≤ mvObj hU β r (solve (y l)).1 := by
  dsimp only
  calc mvPseudoOptVal hU β r (mvFixedPointSeq hU β r solve y₀ (l + 1))
      ≤ mvPseudoObj hU β r (solve (mvFixedPointSeq hU β r solve y₀ l)).1
          (mvFixedPointSeq hU β r solve y₀ (l + 1)) :=
        mvPseudoOptVal_le hU β r _ _
    _ = mvObj hU β r (solve (mvFixedPointSeq hU β r solve y₀ l)).1 := by
        rw [mvFixedPointSeq_succ_eq_mvMean, mvPseudoObj_mvMean]

/-- **One-step objective descent along fixed-point iteration (`0 ≤ β`):**
`mvObj hU β r (d_{l+1}) ≤ mvObj hU β r (d_l)`. -/
theorem mvObj_fixedPointSeq_succ_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) (l : ℕ) :
    let y := mvFixedPointSeq hU β r solve y₀
    mvObj hU β r (solve (y (l + 1))).1 ≤ mvObj hU β r (solve (y l)).1 :=
  (mvObj_fixedPointSeq_le_mvPseudoOptVal hU hβ r solve y₀ (l + 1)).trans
    (mvPseudoOptVal_fixedPointSeq_succ_le_mvObj hU β r solve y₀ l)

/-- **One-step auxiliary value descent along fixed-point iteration (`0 ≤ β`):**
`mvPseudoOptVal hU β r (y_{l+1}) ≤ mvPseudoOptVal hU β r (y_l)`. -/
theorem mvPseudoOptVal_fixedPointSeq_succ_le {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) (l : ℕ) :
    let y := mvFixedPointSeq hU β r solve y₀
    mvPseudoOptVal hU β r (y (l + 1)) ≤ mvPseudoOptVal hU β r (y l) :=
  (mvPseudoOptVal_fixedPointSeq_succ_le_mvObj hU β r solve y₀ l).trans
    (mvObj_fixedPointSeq_le_mvPseudoOptVal hU hβ r solve y₀ l)

/-- Global antitone monotonicity of `l ↦ mvObj hU β r (d_l)` for `0 ≤ β`. -/
theorem antitone_mvObj_fixedPointSeq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) :
    Antitone (fun l ↦ mvObj hU β r (solve (mvFixedPointSeq hU β r solve y₀ l)).1) :=
  antitone_nat_of_succ_le (mvObj_fixedPointSeq_succ_le hU hβ r solve y₀)

/-- Global antitone monotonicity of `l ↦ mvPseudoOptVal hU β r (y_l)` for `0 ≤ β`. -/
theorem antitone_mvPseudoOptVal_fixedPointSeq {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 ≤ β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) :
    Antitone (fun l ↦ mvPseudoOptVal hU β r (mvFixedPointSeq hU β r solve y₀ l)) :=
  antitone_nat_of_succ_le (mvPseudoOptVal_fixedPointSeq_succ_le hU hβ r solve y₀)

/-- **Strict auxiliary value descent (`0 < β`):** whenever `y_{l+1} ≠ y_l`,
`mvPseudoOptVal hU β r (y_{l+1}) < mvPseudoOptVal hU β r (y_l)`. -/
theorem mvPseudoOptVal_fixedPointSeq_succ_lt {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 < β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) {l : ℕ}
    (hne : mvFixedPointSeq hU β r solve y₀ (l + 1) ≠ mvFixedPointSeq hU β r solve y₀ l) :
    let y := mvFixedPointSeq hU β r solve y₀
    mvPseudoOptVal hU β r (y (l + 1)) < mvPseudoOptVal hU β r (y l) := by
  dsimp only
  let y := mvFixedPointSeq hU β r solve y₀
  have h1 : mvPseudoOptVal hU β r (y (l + 1)) ≤ mvObj hU β r (solve (y l)).1 :=
    mvPseudoOptVal_fixedPointSeq_succ_le_mvObj hU β r solve y₀ l
  have hsq : 0 < β * (y l - y (l + 1)) ^ 2 :=
    mul_pos hβ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  have h2 : mvObj hU β r (solve (y l)).1 < mvPseudoOptVal hU β r (y l) := by
    have heq := (solve (y l)).2
    rw [mvPseudoObj_eq, ← mvFixedPointSeq_succ_eq_mvMean] at heq
    linarith
  exact h1.trans_lt h2

/-- At any fixed point `mvFixedPointStep hU β r solve y = y`, the auxiliary optimum coincides with
`mvObj hU β r (solve y).1`. -/
theorem mvPseudoOptVal_eq_mvObj_of_fixedPoint {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (β : ℝ) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    {y : ℝ} (hfix : mvFixedPointStep hU β r solve y = y) :
    mvPseudoOptVal hU β r y = mvObj hU β r (solve y).1 := by
  have heq := (solve y).2
  have hmean : mvMean hU r (solve y).1 = y := hfix
  rw [mvPseudoObj_eq, hmean, sub_self, sq, mul_zero, mul_zero, add_zero] at heq
  exact heq.symm

/-- Once `mvFixedPointSeq` reaches `y_{N+1} = y_N`, the sequence remains constant for all
`k ≥ N`. -/
theorem mvFixedPointSeq_eq_of_fixed {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (β : ℝ)
    (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) {N : ℕ}
    (hfix : mvFixedPointSeq hU β r solve y₀ (N + 1) = mvFixedPointSeq hU β r solve y₀ N) :
    ∀ k : ℕ, N ≤ k → mvFixedPointSeq hU β r solve y₀ k = mvFixedPointSeq hU β r solve y₀ N := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, mvFixedPointSeq_succ, ih (Nat.le_add_right N m), ← mvFixedPointSeq_succ,
      hfix]

/-- **Finite-step fixed-point termination (mean-image bound):** for `0 < β`, `mvFixedPointSeq`
hits a fixed point `y_{N+1} = y_N = μ^{solve(y_N)}` within at most
`|(mvMean hU r) '' univ|` iterations. -/
theorem exists_mvFixedPointSeq_fixed_le_card_image {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) :
    let y := mvFixedPointSeq hU β r solve y₀
    ∃ N : ℕ, N ≤ (Finset.image (mvMean hU r) Finset.univ).card ∧
      y (N + 1) = y N ∧ y N = mvMean hU r (solve (y N)).1 := by
  classical
  dsimp only
  let y := mvFixedPointSeq hU β r solve y₀
  let M : Finset ℝ := Finset.image (mvMean hU r) Finset.univ
  have hmaps : ∀ k ∈ Finset.range (M.card + 1), y (k + 1) ∈ M := fun k _ ↦
    Finset.mem_image.mpr ⟨(solve (y k)).1, Finset.mem_univ _, rfl⟩
  have hcard : M.card < (Finset.range (M.card + 1)).card := by
    rw [Finset.card_range]; exact Nat.lt_succ_self M.card
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hanti : Antitone (fun l ↦ mvPseudoOptVal hU β r (y l)) :=
    antitone_mvPseudoOptVal_fixedPointSeq hU hβ.le r solve y₀
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hj_le : j ≤ M.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hi1_le : i + 1 ≤ M.card := (Nat.succ_le_of_lt hlt).trans hj_le
  have hfix : y (i + 1 + 1) = y (i + 1) := by
    by_contra hne
    have hlt_val := mvPseudoOptVal_fixedPointSeq_succ_lt hU hβ r solve y₀ hne
    have hle_val : mvPseudoOptVal hU β r (y (j + 1)) ≤ mvPseudoOptVal hU β r (y (i + 1 + 1)) :=
      hanti (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
    have hval_eq : mvPseudoOptVal hU β r (y (j + 1)) = mvPseudoOptVal hU β r (y (i + 1)) := by
      rw [heq]
    linarith
  exact ⟨i + 1, hi1_le, hfix, hfix.symm.trans rfl⟩

/-- **Finite-step fixed-point termination (policy-space bound):** for `0 < β`, `mvFixedPointSeq`
hits a fixed point `y_{N+1} = y_N = μ^{solve(y_N)}` within at most `Fintype.card (S → A)`
iterations. -/
theorem exists_mvFixedPointSeq_fixed_le_card {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {β : ℝ} (hβ : 0 < β) (r : S → A → ℝ)
    (solve : (y : ℝ) → {d : S → A // mvPseudoObj hU β r d y = mvPseudoOptVal hU β r y})
    (y₀ : ℝ) :
    let y := mvFixedPointSeq hU β r solve y₀
    ∃ N : ℕ, N ≤ Fintype.card (S → A) ∧
      y (N + 1) = y N ∧ y N = mvMean hU r (solve (y N)).1 := by
  obtain ⟨N, hN, hfix, hmean⟩ := exists_mvFixedPointSeq_fixed_le_card_image hU hβ r solve y₀
  have hle : (Finset.image (mvMean hU r) Finset.univ).card ≤ Fintype.card (S → A) :=
    Finset.card_image_le.trans_eq (Finset.card_univ)
  exact ⟨N, hN.trans hle, hfix, hmean⟩

/-- **Finite-step fixed-point termination (canonical greedy solver):** for `0 < β`, iterating
with `mvPseudoGreedySolver` reaches a fixed point within at most `Fintype.card (S → A)` steps. -/
theorem exists_mvFixedPointSeq_greedy_fixed {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {β : ℝ}
    (hβ : 0 < β) (r : S → A → ℝ) (y₀ : ℝ) :
    let y := mvFixedPointSeq hU β r (mvPseudoGreedySolver hU β r) y₀
    ∃ N : ℕ, N ≤ Fintype.card (S → A) ∧
      y (N + 1) = y N ∧ y N = mvMean hU r (optimalAvgGreedyRule hU (mvAuxCost β 1 r (y N))) :=
  exists_mvFixedPointSeq_fixed_le_card hU hβ r (mvPseudoGreedySolver hU β r) y₀

end FixedPointIteration

/-! ### 4. Large-`β` Pure Variance Approximation -/

section LargeBetaVarianceLimit

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

/-- **Exact finite-threshold variance minimization for large `β`:** there exists `β₀ > 0` such
that for every `β > β₀`, every deterministic policy `dstar` attaining `mvOptVal hU β r` is a
global variance minimizer (`mvVar hU r dstar = mvGenOptVal hU 1 0 r`). -/
theorem exists_mvVar_eq_min_of_large_beta {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (r : S → A → ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ < β → ∀ dstar : S → A,
      mvObj hU β r dstar = mvOptVal hU β r → mvVar hU r dstar = mvGenOptVal hU 1 0 r := by
  classical
  have : Nonempty S := hU.nonempty_state
  let σmin : ℝ := mvGenOptVal hU 1 0 r
  have hσ_le (d : S → A) : σmin ≤ mvVar hU r d := by
    simpa only [σmin, mvGenObj_zero_right] using mvGenOptVal_le hU 1 0 r d
  obtain ⟨d₀, hd₀⟩ := exists_mvGenObj_eq_mvGenOptVal hU 1 0 r
  have hd₀_var : mvVar hU r d₀ = σmin := by
    simpa only [σmin, mvGenObj_zero_right] using hd₀
  let bad : Finset (S → A) := Finset.univ.filter (fun d ↦ σmin < mvVar hU r d)
  by_cases hbad : bad.Nonempty
  · let Δ : ℝ := bad.inf' hbad (fun d ↦ mvVar hU r d - σmin)
    have hΔpos : 0 < Δ := by
      obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_inf' hbad (fun d ↦ mvVar hU r d - σmin)
      dsimp only [Δ]
      rw [hdeq]
      exact sub_pos.mpr (Finset.mem_filter.mp hd).2
    let R : ℝ := mvMaxReward r - mvMinReward r
    have hR0 : 0 ≤ R := sub_nonneg.mpr (mvMinReward_le_mvMaxReward r)
    refine ⟨(R + 1) / Δ, div_pos (by linarith) hΔpos, fun β hβ dstar hdstar ↦ ?_⟩
    have hβ0 : 0 < β := (div_pos (by linarith) hΔpos).trans hβ
    have hle_opt : mvObj hU β r dstar ≤ mvObj hU β r d₀ := hdstar ▸ mvOptVal_le hU β r d₀
    rw [mvObj_eq_sub, mvObj_eq_sub, hd₀_var] at hle_opt
    have hR_bound : mvMean hU r dstar - mvMean hU r d₀ ≤ R := by
      have h1 := mvMean_mem_Icc hU r dstar
      have h2 := mvMean_mem_Icc hU r d₀
      linarith [h1.2, h2.1]
    have hvar_diff : β * (mvVar hU r dstar - σmin) ≤ R := by linarith
    by_contra hne
    have hstrict : σmin < mvVar hU r dstar := lt_of_le_of_ne (hσ_le dstar) (Ne.symm hne)
    have hmem : dstar ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ dstar, hstrict⟩
    have hΔle : Δ ≤ mvVar hU r dstar - σmin := Finset.inf'_le _ hmem
    have h1 : R + 1 < β * Δ := by
      rw [← div_mul_cancel₀ (R + 1) hΔpos.ne']
      exact mul_lt_mul_of_pos_right hβ hΔpos
    have h2 : β * Δ ≤ β * (mvVar hU r dstar - σmin) := mul_le_mul_of_nonneg_left hΔle hβ0.le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    refine ⟨1, one_pos, fun _ _ dstar _ ↦ ?_⟩
    have hnot : dstar ∉ bad := by rw [hbad]; exact Finset.notMem_empty dstar
    have hle : mvVar hU r dstar ≤ σmin := by
      simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hnot
    exact le_antisymm hle (hσ_le dstar)

/-- **Lexicographic tie-breaking at large `β`:** for sufficiently large `β`, any policy `dstar`
attaining `mvOptVal hU β r` both minimizes `mvVar` and maximizes `mvMean` among all
minimum-variance policies. -/
theorem exists_mvVar_eq_min_and_mvMean_ge_of_large_beta {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (r : S → A → ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ < β → ∀ dstar : S → A,
      mvObj hU β r dstar = mvOptVal hU β r →
        mvVar hU r dstar = mvGenOptVal hU 1 0 r ∧
          ∀ d : S → A, mvVar hU r d = mvGenOptVal hU 1 0 r → mvMean hU r d ≤ mvMean hU r dstar := by
  obtain ⟨β₀, hβ₀, hspec⟩ := exists_mvVar_eq_min_of_large_beta hU r
  refine ⟨β₀, hβ₀, fun β hβ dstar hdstar ↦ ?_⟩
  have hvar := hspec β hβ dstar hdstar
  refine ⟨hvar, fun d hd ↦ ?_⟩
  have hle : mvObj hU β r dstar ≤ mvObj hU β r d := hdstar ▸ mvOptVal_le hU β r d
  rw [mvObj_eq_sub, mvObj_eq_sub, hvar, hd] at hle
  linarith

/-- **Asymptotic variance approximation:** `mvOptVal hU β r / β → mvGenOptVal hU 1 0 r` as
`β → +∞`. -/
theorem tendsto_mvOptVal_div_atTop {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (r : S → A → ℝ) :
    Tendsto (fun β : ℝ ↦ mvOptVal hU β r / β) atTop (𝓝 (mvGenOptVal hU 1 0 r)) := by
  let σmin : ℝ := mvGenOptVal hU 1 0 r
  obtain ⟨d₀, hd₀⟩ := exists_mvGenObj_eq_mvGenOptVal hU 1 0 r
  have hd₀_var : mvVar hU r d₀ = σmin := by simpa only [σmin, mvGenObj_zero_right] using hd₀
  have hlow : Tendsto (fun β : ℝ ↦ σmin - mvMaxReward r / β) atTop (𝓝 σmin) := by
    simpa only [id_eq, sub_zero] using
      (tendsto_const_nhds (x := σmin)).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hhigh : Tendsto (fun β : ℝ ↦ σmin - mvMinReward r / β) atTop (𝓝 σmin) := by
    simpa only [id_eq, sub_zero] using
      (tendsto_const_nhds (x := σmin)).sub (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    obtain ⟨dstar, hdstar⟩ := exists_mvObj_eq_mvOptVal hU β r
    have hvar : σmin ≤ mvVar hU r dstar := by
      simpa only [σmin, mvGenObj_zero_right] using mvGenOptVal_le hU 1 0 r dstar
    have hmean : mvMean hU r dstar ≤ mvMaxReward r := (mvMean_mem_Icc hU r dstar).2
    have hmul : β * σmin - mvMaxReward r ≤ mvOptVal hU β r := by
      rw [← hdstar, mvObj_eq_sub]
      linarith [mul_le_mul_of_nonneg_left hvar hβ.le]
    calc σmin - mvMaxReward r / β
        = (β * σmin - mvMaxReward r) / β := by field_simp [hβ.ne']
      _ ≤ mvOptVal hU β r / β := div_le_div_of_nonneg_right hmul hβ.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hmean : mvMinReward r ≤ mvMean hU r d₀ := (mvMean_mem_Icc hU r d₀).1
    have hmul : mvOptVal hU β r ≤ β * σmin - mvMinReward r := by
      have hle := mvOptVal_le hU β r d₀
      rw [mvObj_eq_sub, hd₀_var] at hle
      linarith
    calc mvOptVal hU β r / β
        ≤ (β * σmin - mvMinReward r) / β := div_le_div_of_nonneg_right hmul hβ.le
      _ = σmin - mvMinReward r / β := by field_simp [hβ.ne']

end LargeBetaVarianceLimit

/-! ### 5. Concrete `[Nontrivial]` `Fin 2 × Bool` Sharpness and Trap Witnesses -/

section Witnesses

private lemma posMvMDP_stationary (d : Fin 2 → Bool) :
    let hPd := isUnichainMDP_posMvMDP.2.2.isUnichain_deterministic d
    policyStationary hPd =
      if d 1 then (if d 0 then (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        else (fun s : Fin 2 ↦ if s = 0 then (1 / 3 : ℝ) else 2 / 3))
      else (fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0) := by
  dsimp only
  let hPd := isUnichainMDP_posMvMDP.2.2.isUnichain_deterministic d
  let ν : Fin 2 → ℝ :=
    if d 1 then (if d 0 then (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      else (fun s : Fin 2 ↦ if s = 0 then (1 / 3 : ℝ) else 2 / 3))
    else (fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0)
  have hprob : IsProbDist ν := by
    rw [isProbDist_iff]
    cases hd0 : d 0 <;> cases hd1 : d 1 <;>
      exact ⟨fun s ↦ by fin_cases s <;> norm_num [ν, hd0, hd1],
        by norm_num [ν, hd0, hd1, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure
      (mdpPolicyTransitionMatrix posMvMDP (deterministicPolicyMatrix d)) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    cases hd0 : d 0 <;> cases hd1 : d 1 <;> fin_cases j <;>
      norm_num [ν, Fin.sum_univ_two, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
        posMvMDP_apply, hd0, hd1]
  exact (eq_policyStationary hPd hprob hstat).symm

private lemma posMvMDP_mvMean_val (d : Fin 2 → Bool) :
    mvMean isUnichainMDP_posMvMDP.2.2 posMvReward d =
      if d 1 then (if d 0 then (2 : ℝ) else 8 / 3) else 1 := by
  rw [mvMean_eq_sum, posMvMDP_stationary]
  cases hd0 : d 0 <;> cases hd1 : d 1 <;>
    norm_num [Fin.sum_univ_two, posMvReward_apply, hd0, hd1]

private lemma posMvMDP_mvVar_val (d : Fin 2 → Bool) :
    mvVar isUnichainMDP_posMvMDP.2.2 posMvReward d =
      if d 1 then (if d 0 then (4 : ℝ) else 32 / 9) else 0 := by
  rw [mvVar_eq_sum, posMvMDP_mvMean_val, posMvMDP_stationary]
  cases hd0 : d 0 <;> cases hd1 : d 1 <;>
    norm_num [Fin.sum_univ_two, posMvReward_apply, hd0, hd1]

private lemma negMvMDP_stationary {π : Matrix (Fin 2) Bool ℝ} (hπ : IsStochasticMatrix π) :
    let hPπ := isUnichainMDP_negMvMDP.2.2.isUnichain_stochastic hπ
    policyStationary hPπ = fun s : Fin 2 ↦ if s = 0 then (1 : ℝ) else 0 := by
  dsimp only
  let hPπ := isUnichainMDP_negMvMDP.2.2.isUnichain_stochastic hπ
  let ν : Fin 2 → ℝ := fun s ↦ if s = 0 then 1 else 0
  have hprob : IsProbDist ν :=
    isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num [ν], by norm_num [ν, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix negMvMDP π) ν := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    fin_cases j
    · simp only [ν, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, add_zero,
        mdpPolicyTransitionMatrix_apply, negMvMDP_apply, one_mul, zero_mul]
      simpa [Fintype.sum_bool] using hπ.row_sum 0
    · simp [ν, mdpPolicyTransitionMatrix_apply, negMvMDP_apply]
  exact (eq_policyStationary hPπ hprob hstat).symm

private lemma negMvMDP_det_mean_var_obj (r : Fin 2 → Bool → ℝ) (β : ℝ) (d : Fin 2 → Bool) :
    let hU := isUnichainMDP_negMvMDP.2.2
    mvMean hU r d = r 0 (d 0) ∧ mvVar hU r d = 0 ∧ mvObj hU β r d = -r 0 (d 0) := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  have hm : mvMean hU r d = r 0 (d 0) := by
    rw [mvMean_eq_sum, negMvMDP_stationary (isStochasticMatrix_deterministicPolicyMatrix d)]
    norm_num [Fin.sum_univ_two]
  have hv : mvVar hU r d = 0 := by
    rw [mvVar_eq_sum, negMvMDP_stationary (isStochasticMatrix_deterministicPolicyMatrix d), hm]
    norm_num [Fin.sum_univ_two]
  have ho : mvObj hU β r d = -r 0 (d 0) := by rw [mvObj_eq_sub, hm, hv]; ring
  exact ⟨hm, hv, ho⟩

/-- **Sharpness counterexample (`β = -1 < 0`) on `negMvMDP` / `negMvReward`:**
at `β = -1 < 0`, `uniformPolicyMatrix` satisfies the half-plane lower-mean inequality relative to
`dtilde ≡ true`, yet strictly beats `dtilde` (`-6 < -4`). -/
theorem negMvMDP_lemma4_sharpness_of_neg_beta :
    let hU := isUnichainMDP_negMvMDP.2.2
    let dtilde : Fin 2 → Bool := fun _ ↦ true
    let π : Matrix (Fin 2) Bool ℝ := uniformPolicyMatrix
    let hπ : IsStochasticMatrix π := isStochasticMatrix_uniformPolicyMatrix
    let hPπ := hU.isUnichain_stochastic hπ
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvStochMean negMvReward hPπ ≤
        mvMean hU negMvReward dtilde - (-1) * mvVar hU negMvReward dtilde ∧
      mvStochObj (-1) negMvReward hPπ < mvObj hU (-1) negMvReward dtilde := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  let dtilde : Fin 2 → Bool := fun _ ↦ true
  let π : Matrix (Fin 2) Bool ℝ := uniformPolicyMatrix
  let hπ : IsStochasticMatrix π := isStochasticMatrix_uniformPolicyMatrix
  let hPπ := hU.isUnichain_stochastic hπ
  have hd := negMvMDP_det_mean_var_obj negMvReward (-1) dtilde
  have hm_d : mvMean hU negMvReward dtilde = 4 := by rw [hd.1, negMvReward_apply]; norm_num
  have hv_d : mvVar hU negMvReward dtilde = 0 := hd.2.1
  have hobj_d : mvObj hU (-1) negMvReward dtilde = -4 := by rw [hd.2.2, negMvReward_apply]; norm_num
  have hm_π : mvStochMean negMvReward hPπ = 2 := by
    rw [mvStochMean_eq_sum]
    simp_rw [policyStateActionOccupancy_apply, negMvMDP_stationary hπ, π, uniformPolicyMatrix_apply]
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, negMvReward_apply]
  have hv_π : mvStochVar negMvReward hPπ = 4 := by
    rw [mvStochVar_eq_sum]
    simp_rw [policyStateActionOccupancy_apply, negMvMDP_stationary hπ, hm_π, π,
      uniformPolicyMatrix_apply]
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, negMvReward_apply]
  have hobj_π : mvStochObj (-1) negMvReward hPπ = -6 := by
    rw [mvStochObj_def, mvStochGenObj_def, hm_π, hv_π]; norm_num
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;> linarith

/-- **Sharpness counterexample (`w = 0, β = 1`) on `negMvMDP` / `negMvReward`:**
at `w = 0, β = 1`, `d ≡ false` satisfies `μ^d ≤ μ^π - 1 * σ^π` relative to the `(3/4, 1/4)`
stationary policy `π`, yet strictly beats `π` in pure variance (`0 < 3`). -/
theorem negMvMDP_lemma4_sharpness_of_zero_weight :
    let hU := isUnichainMDP_negMvMDP.2.2
    let π : Matrix (Fin 2) Bool ℝ := Matrix.of fun _ a ↦ if a then 3 / 4 else 1 / 4
    let d : Fin 2 → Bool := fun _ ↦ false
    ∃ (hπ : IsStochasticMatrix π),
      let hPπ := hU.isUnichain_stochastic hπ
      Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
        mvMean hU negMvReward d ≤ mvStochMean negMvReward hPπ - 1 * mvStochVar negMvReward hPπ ∧
        mvGenObj hU 1 0 negMvReward d < mvStochGenObj 1 0 negMvReward hPπ := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  let π : Matrix (Fin 2) Bool ℝ := Matrix.of fun _ a ↦ if a then 3 / 4 else 1 / 4
  let d : Fin 2 → Bool := fun _ ↦ false
  have hπ : IsStochasticMatrix π :=
    ⟨fun s a ↦ by cases a <;> norm_num [π], fun s ↦ by norm_num [π, Fintype.sum_bool]⟩
  let hPπ := hU.isUnichain_stochastic hπ
  have hd := negMvMDP_det_mean_var_obj negMvReward 1 d
  have hm_d : mvMean hU negMvReward d = 0 := by rw [hd.1, negMvReward_apply]; norm_num
  have hgen_d : mvGenObj hU 1 0 negMvReward d = 0 := by rw [mvGenObj_zero_right, hd.2.1]
  have hm_π : mvStochMean negMvReward hPπ = 3 := by
    rw [mvStochMean_eq_sum]
    simp_rw [policyStateActionOccupancy_apply, negMvMDP_stationary hπ]
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, negMvReward_apply, π]
  have hv_π : mvStochVar negMvReward hPπ = 3 := by
    rw [mvStochVar_eq_sum]
    simp_rw [policyStateActionOccupancy_apply, negMvMDP_stationary hπ, hm_π]
    norm_num [Fin.sum_univ_two, Fintype.sum_bool, negMvReward_apply, π]
  have hgen_π : mvStochGenObj 1 0 negMvReward hPπ = 3 := by rw [mvStochGenObj_zero_right, hv_π]
  refine ⟨hπ, inferInstance, inferInstance, ?_, ?_⟩ <;> linarith

/-- **Deterministic sharpness counterexample (`β = -1 < 0`) on `posMvMDP` / `posMvReward`:**
deterministic policies `dtilde ≡ true` and `d s = decide (s ≠ 0)` satisfy
`μ^d ≤ μ^{dtilde} - (-1) * σ^{dtilde}`, yet `mvObj hU (-1) posMvReward d < mvObj hU (-1)
posMvReward dtilde` (`-56/9 < -6`). -/
theorem posMvMDP_lemma4_sharpness_of_neg_beta :
    let hU := isUnichainMDP_posMvMDP.2.2
    let dtilde : Fin 2 → Bool := fun _ ↦ true
    let d : Fin 2 → Bool := fun s ↦ decide (s ≠ 0)
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvMean hU posMvReward d ≤
        mvMean hU posMvReward dtilde - (-1) * mvVar hU posMvReward dtilde ∧
      mvObj hU (-1) posMvReward d < mvObj hU (-1) posMvReward dtilde := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  let dtilde : Fin 2 → Bool := fun _ ↦ true
  let d : Fin 2 → Bool := fun s ↦ decide (s ≠ 0)
  have hmt : mvMean hU posMvReward dtilde = 2 := by rw [posMvMDP_mvMean_val]; simp [dtilde]
  have hvt : mvVar hU posMvReward dtilde = 4 := by rw [posMvMDP_mvVar_val]; simp [dtilde]
  have hmd : mvMean hU posMvReward d = 8 / 3 := by rw [posMvMDP_mvMean_val]; simp [d]
  have hvd : mvVar hU posMvReward d = 32 / 9 := by rw [posMvMDP_mvVar_val]; simp [d]
  have hot : mvObj hU (-1) posMvReward dtilde = -6 := by rw [mvObj_eq_sub, hmt, hvt]; norm_num
  have hod : mvObj hU (-1) posMvReward d = -(56 / 9) := by rw [mvObj_eq_sub, hmd, hvd]; norm_num
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;> linarith

/-- **Deterministic sharpness counterexample (`w = 0, β = 1`) on `posMvMDP`:**
with scaled reward `r s a = posMvReward s a / 4`, deterministic policies `dtilde ≡ true` and
`d ≡ false` satisfy `μ^d ≤ μ^{dtilde} - 1 * σ^{dtilde}`, yet `mvGenObj hU 1 0 r d <
mvGenObj hU 1 0 r dtilde` (`0 < 1/4`). -/
theorem posMvMDP_lemma4_sharpness_of_zero_weight :
    let hU := isUnichainMDP_posMvMDP.2.2
    let r : Fin 2 → Bool → ℝ := fun s a ↦ posMvReward s a / 4
    let dtilde : Fin 2 → Bool := fun _ ↦ true
    let d : Fin 2 → Bool := fun _ ↦ false
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvMean hU r d ≤ mvMean hU r dtilde - 1 * mvVar hU r dtilde ∧
      mvGenObj hU 1 0 r d < mvGenObj hU 1 0 r dtilde := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  let r : Fin 2 → Bool → ℝ := fun s a ↦ posMvReward s a / 4
  let dtilde : Fin 2 → Bool := fun _ ↦ true
  let d : Fin 2 → Bool := fun _ ↦ false
  have hm_t : mvMean hU r dtilde = 1 / 2 := by
    rw [mvMean_eq_sum, posMvMDP_stationary]
    norm_num [Fin.sum_univ_two, r, posMvReward_apply, dtilde]
  have hv_t : mvVar hU r dtilde = 1 / 4 := by
    rw [mvVar_eq_sum, posMvMDP_stationary, hm_t]
    norm_num [Fin.sum_univ_two, r, posMvReward_apply, dtilde]
  have hm_d : mvMean hU r d = 1 / 4 := by
    rw [mvMean_eq_sum, posMvMDP_stationary]
    norm_num [Fin.sum_univ_two, r, posMvReward_apply, d]
  have hv_d : mvVar hU r d = 0 := by
    rw [mvVar_eq_sum, posMvMDP_stationary, hm_d]
    norm_num [Fin.sum_univ_two, r, posMvReward_apply, d]
  have hg_t : mvGenObj hU 1 0 r dtilde = 1 / 4 := by rw [mvGenObj_zero_right, hv_t]
  have hg_d : mvGenObj hU 1 0 r d = 0 := by rw [mvGenObj_zero_right, hv_d]
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩ <;> linarith

/-- **Sharpness of `0 < β` for the slope-`β` variance region on `posMvMDP`:**
for both `β = 0` (under totalized division `/ 0 = 0`) and `β = -1 < 0`, `dtilde ≡ false` and
`d ≡ true` satisfy both `μ^d ∈ [μ^{dtilde} - β * σ^{dtilde}, +∞)` and
`σ^d ∈ [σ^{dtilde} + (μ^d - μ^{dtilde}) / β, +∞)`, yet `mvObj hU β posMvReward d <
mvObj hU β posMvReward dtilde`. -/
theorem posMvMDP_lemma4_part2_sharpness :
    let hU := isUnichainMDP_posMvMDP.2.2
    let dtilde : Fin 2 → Bool := fun _ ↦ false
    let d : Fin 2 → Bool := fun _ ↦ true
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (mvMean hU posMvReward dtilde - 0 * mvVar hU posMvReward dtilde ≤ mvMean hU posMvReward d ∧
        mvVar hU posMvReward dtilde +
            (mvMean hU posMvReward d - mvMean hU posMvReward dtilde) / 0 ≤
          mvVar hU posMvReward d ∧
        mvObj hU 0 posMvReward d < mvObj hU 0 posMvReward dtilde) ∧
      (mvMean hU posMvReward dtilde - (-1) * mvVar hU posMvReward dtilde ≤
          mvMean hU posMvReward d ∧
        mvVar hU posMvReward dtilde +
            (mvMean hU posMvReward d - mvMean hU posMvReward dtilde) / (-1) ≤
          mvVar hU posMvReward d ∧
        mvObj hU (-1) posMvReward d < mvObj hU (-1) posMvReward dtilde) := by
  dsimp only
  let hU := isUnichainMDP_posMvMDP.2.2
  let dtilde : Fin 2 → Bool := fun _ ↦ false
  let d : Fin 2 → Bool := fun _ ↦ true
  have hmt : mvMean hU posMvReward dtilde = 1 := by rw [posMvMDP_mvMean_val]; simp [dtilde]
  have hvt : mvVar hU posMvReward dtilde = 0 := by rw [posMvMDP_mvVar_val]; simp [dtilde]
  have hmd : mvMean hU posMvReward d = 2 := by rw [posMvMDP_mvMean_val]; simp [d]
  have hvd : mvVar hU posMvReward d = 4 := by rw [posMvMDP_mvVar_val]; simp [d]
  have ho0t : mvObj hU 0 posMvReward dtilde = -1 := by rw [mvObj_eq_sub, hmt, hvt]; norm_num
  have ho0d : mvObj hU 0 posMvReward d = -2 := by rw [mvObj_eq_sub, hmd, hvd]; norm_num
  have ho1t : mvObj hU (-1) posMvReward dtilde = -1 := by rw [mvObj_eq_sub, hmt, hvt]; norm_num
  have ho1d : mvObj hU (-1) posMvReward d = -6 := by rw [mvObj_eq_sub, hmd, hvd]; norm_num
  refine ⟨inferInstance, inferInstance, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · linarith
  · rw [div_zero]; linarith
  · linarith
  · linarith
  · change mvVar hU posMvReward dtilde +
      (mvMean hU posMvReward d - mvMean hU posMvReward dtilde) / (-1) ≤ mvVar hU posMvReward d
    rw [hvt, hmd, hmt, hvd]; norm_num
  · linarith

/-- Reward function on `Fin 2 × Bool` creating a suboptimal fixed-point trap at `y₀ = 0` under
`negMvMDP`: `r 0 true = 2` and `0` elsewhere. -/
def localOptTrapReward : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 ∧ a = true then 2 else 0

lemma localOptTrapReward_def :
    localOptTrapReward = fun s a ↦ if s = 0 ∧ a = true then (2 : ℝ) else 0 := rfl

@[simp, grind =]
lemma localOptTrapReward_apply (s : Fin 2) (a : Bool) :
    localOptTrapReward s a = if s = 0 ∧ a = true then 2 else 0 := rfl

private lemma localOptTrap_mean_var_obj (d : Fin 2 → Bool) :
    let hU := isUnichainMDP_negMvMDP.2.2
    mvMean hU localOptTrapReward d = (if d 0 then 2 else 0) ∧
      mvVar hU localOptTrapReward d = 0 ∧
      mvObj hU 1 localOptTrapReward d = (if d 0 then -2 else 0) := by
  dsimp only
  have h := negMvMDP_det_mean_var_obj localOptTrapReward 1 d
  refine ⟨?_, h.2.1, ?_⟩
  · rw [h.1, localOptTrapReward_apply]; cases d 0 <;> simp
  · rw [h.2.2, localOptTrapReward_apply]; cases d 0 <;> norm_num

/-- **Suboptimal local-optimum trap witness on `Fin 2 × Bool`:** on `negMvMDP` with
`localOptTrapReward` and `β = 1`, for *every* optimal auxiliary solver `solve`, starting
`mvFixedPointSeq` at `y₀ = 0` immediately fixes `y_1 = 0` (`y_n = 0` for all `n`) with objective
`0`, whereas `fun _ ↦ true` attains the global optimum `mvOptVal = -2 < 0`. -/
theorem localOptTrap_witness :
    let hU := isUnichainMDP_negMvMDP.2.2
    ∀ (solve : (y : ℝ) →
        {d : Fin 2 → Bool // mvPseudoObj hU 1 localOptTrapReward d y =
          mvPseudoOptVal hU 1 localOptTrapReward y}),
      Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
        mvFixedPointStep hU 1 localOptTrapReward solve 0 = 0 ∧
        (∀ n : ℕ, mvFixedPointSeq hU 1 localOptTrapReward solve 0 n = 0) ∧
        mvObj hU 1 localOptTrapReward (fun _ ↦ true) = -2 ∧
        mvObj hU 1 localOptTrapReward (fun _ ↦ false) = 0 ∧
        mvObj hU 1 localOptTrapReward (solve 0).1 = 0 ∧
        mvOptVal hU 1 localOptTrapReward = -2 ∧
        mvOptVal hU 1 localOptTrapReward < mvObj hU 1 localOptTrapReward (solve 0).1 := by
  dsimp only
  let hU := isUnichainMDP_negMvMDP.2.2
  intro solve
  let d₀ := (solve 0).1
  have hps_false : mvPseudoObj hU 1 localOptTrapReward (fun _ ↦ false) 0 = 0 := by
    rw [mvPseudoObj_eq]
    have h := localOptTrap_mean_var_obj (fun _ ↦ false)
    norm_num [h.1, h.2.2]
  have hps_d0 : mvPseudoObj hU 1 localOptTrapReward d₀ 0 ≤ 0 := by
    calc mvPseudoObj hU 1 localOptTrapReward d₀ 0
        = mvPseudoOptVal hU 1 localOptTrapReward 0 := (solve 0).2
      _ ≤ mvPseudoObj hU 1 localOptTrapReward (fun _ ↦ false) 0 :=
          mvPseudoOptVal_le hU 1 localOptTrapReward (fun _ ↦ false) 0
      _ = 0 := hps_false
  have hd0_val : d₀ 0 = false := by
    by_contra htrue
    have hd0_true : d₀ 0 = true := Bool.eq_true_of_not_eq_false htrue
    have h := localOptTrap_mean_var_obj d₀
    rw [mvPseudoObj_eq, h.1, h.2.2, hd0_true] at hps_d0
    norm_num at hps_d0
  have hd0_obj := localOptTrap_mean_var_obj d₀
  have hstep0 : mvFixedPointStep hU 1 localOptTrapReward solve 0 = 0 := by
    rw [mvFixedPointStep_apply, hd0_obj.1, hd0_val]
    simp
  have hseq0 : ∀ n : ℕ, mvFixedPointSeq hU 1 localOptTrapReward solve 0 n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [mvFixedPointSeq_succ, ih, hstep0]
  have htrue_obj : mvObj hU 1 localOptTrapReward (fun _ ↦ true) = -2 := by
    simpa using (localOptTrap_mean_var_obj (fun _ ↦ true)).2.2
  have hfalse_obj : mvObj hU 1 localOptTrapReward (fun _ ↦ false) = 0 := by
    simpa using (localOptTrap_mean_var_obj (fun _ ↦ false)).2.2
  have hd0_obj0 : mvObj hU 1 localOptTrapReward d₀ = 0 := by
    rw [hd0_obj.2.2, hd0_val]; simp
  have hopt : mvOptVal hU 1 localOptTrapReward = -2 := by
    refine le_antisymm
      ((mvOptVal_le hU 1 localOptTrapReward (fun _ ↦ true)).trans_eq htrue_obj) ?_
    obtain ⟨dstar, hdstar⟩ := exists_mvObj_eq_mvOptVal hU 1 localOptTrapReward
    rw [← hdstar, (localOptTrap_mean_var_obj dstar).2.2]
    cases hdstar0 : dstar 0 <;> norm_num
  refine ⟨inferInstance, inferInstance, hstep0, hseq0, htrue_obj, hfalse_obj, hd0_obj0, hopt,
    by linarith⟩

/-- **Canonical greedy-solver local-optimum trap witness on `Fin 2 × Bool`:** starting the
`mvPseudoGreedySolver` fixed-point iteration on `negMvMDP` with `localOptTrapReward` and `β = 1`
at `y₀ = 0` immediately fixes `y = 0` at a strictly suboptimal policy (`mvOptVal = -2 < 0`). -/
theorem localOptTrap_greedy_witness :
    let hU := isUnichainMDP_negMvMDP.2.2
    let solve := mvPseudoGreedySolver hU 1 localOptTrapReward
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      mvFixedPointStep hU 1 localOptTrapReward solve 0 = 0 ∧
      (∀ n : ℕ, mvFixedPointSeq hU 1 localOptTrapReward solve 0 n = 0) ∧
      mvOptVal hU 1 localOptTrapReward = -2 ∧
      mvOptVal hU 1 localOptTrapReward < mvObj hU 1 localOptTrapReward (solve 0).1 := by
  dsimp only
  have h := localOptTrap_witness (mvPseudoGreedySolver isUnichainMDP_negMvMDP.2.2 1
    localOptTrapReward)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2302_13710
