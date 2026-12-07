module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, Konstantin Mishchenko,
   "Learning-Rate-Free Learning by D-Adaptation", arXiv:2301.07733 (v5),
   https://arxiv.org/abs/2301.07733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2301_07733.CoreTheory

/-!
# Non-Asymptotic Convergence of Dual Averaging with D-Adaptation

Formalization of the non-asymptotic convergence theory for Dual Averaging with D-Adaptation in
`opt2022.tex` (`arXiv:2301.07733v5`), proved under standard Lean
axioms.

## Main declarations

- **Truncated binary logarithm and minimum-ratio stopping index**:
  `Papers.arxiv_2301_07733.log2Plus`,
  `Papers.arxiv_2301_07733.distRatio`,
  `Papers.arxiv_2301_07733.minRatioStep`,
  `Papers.arxiv_2301_07733.minRatioStep_le`,
  `Papers.arxiv_2301_07733.distRatio_minRatioStep_le`,
  `Papers.arxiv_2301_07733.distRatio_minRatioStep_eq_inf'`.
- **Minimum-ratio bound for monotone sequences**:
  `Papers.arxiv_2301_07733.distRatio_minRatioStep_le_four_mul_log2Plus`,
  `Papers.arxiv_2301_07733.inf'_distRatio_le_four_mul_log2Plus`,
  `Papers.arxiv_2301_07733.distRatio_minRatioStep_le_four_mul_log2Plus_of_monotone`.
- **Non-asymptotic convergence with regularized stepsize**:
  `Papers.arxiv_2301_07733.daRegAvgIterate_suboptimality_le_sqrt_add`,
  `Papers.arxiv_2301_07733.daRegAvgIterate_suboptimality_le_mul_sqrt`,
  `Papers.arxiv_2301_07733.daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add`,
  `Papers.arxiv_2301_07733.daRegAvgIterate_minRatioStep_suboptimality_le`,
  `Papers.arxiv_2301_07733.exists_daRegAvgIterate_minRatioStep_suboptimality_le_euclidean`.
- **Counterexample to the unregularized intermediate square-root expression**:
  `Papers.arxiv_2301_07733.exists_counterexample_unregularized_sqrt_nonasymp`.
- **Non-asymptotic convergence without stepsize modification**:
  `Papers.arxiv_2301_07733.daAvgIterate_minRatioStep_suboptimality_le_data`,
  `Papers.arxiv_2301_07733.daAvgIterate_minRatioStep_suboptimality_le`.

## Source correspondence

- `opt2022.tex:172-175, 845`: `log2Plus`, `distRatio`, `minRatioStep`.
- `lem:mindk` (`opt2022.tex:839-919`): `distRatio_minRatioStep_le_four_mul_log2Plus`,
  `inf'_distRatio_le_four_mul_log2Plus`.
- `thm:main_nonasymp` (`opt2022.tex:165-180, 922-953`):
  `daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add`,
  `daRegAvgIterate_minRatioStep_suboptimality_le`,
  `exists_daRegAvgIterate_minRatioStep_suboptimality_le_euclidean`,
  `exists_counterexample_unregularized_sqrt_nonasymp`.
- `opt2022.tex:182-185, 954-965`:
  `daAvgIterate_minRatioStep_suboptimality_le_data`,
  `daAvgIterate_minRatioStep_suboptimality_le`.

## Formalization Notes

In `thm:main_nonasymp` (`opt2022.tex:177, 932, 938, 951`) of `arXiv:2301.07733v5`, the intermediate
data-dependent bound for the modified stepsize `γ_{k+1} = 1 / √(G^2 + ∑_{i=0}^k ‖g_i‖^2)` is
written with `√(∑_{k=0}^t ‖g_k‖^2)` instead of `√(G^2 + ∑_{k=0}^t ‖g_k‖^2)`. Because the leading
term in `lem:putting-together` contributes `2 D d_{t+1} / γ_{t+1} = 2 D d_{t+1} √(G^2 + ∑_{k=0}^t
‖g_k‖^2)`, the unregularized intermediate expression can be strictly smaller than `f(xHat_t) - f_*`
when `‖g_k‖ ≪ G` along the first `n` steps, as demonstrated on `EuclideanSpace ℝ (Fin 2)` in
`exists_counterexample_unregularized_sqrt_nonasymp`. Restoring `G^2 +` under the square root gives
`daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add`, while the final worst-case rate
`16 D G log_{2+}(D / d_0) / √(n + 1)` in `opt2022.tex:178` holds verbatim with exact constant `16`
(`daRegAvgIterate_minRatioStep_suboptimality_le`).
-/

public section

open Finset
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2301_07733

/-! ### Truncated binary logarithm and minimum-ratio stopping index -/

/-- Truncated base-2 logarithm `log_{2+}(x) = max(1, log_2(x))`. -/
noncomputable def log2Plus (x : ℝ) : ℝ :=
  max 1 (Real.logb 2 x)

/-- Definitional unfolding of `log2Plus`. -/
theorem log2Plus_def (x : ℝ) : log2Plus x = max 1 (Real.logb 2 x) := by
  rw [log2Plus]

/-- `log2Plus x` is always at least `1`. -/
theorem one_le_log2Plus (x : ℝ) : 1 ≤ log2Plus x :=
  le_max_left 1 (Real.logb 2 x)

/-- Strict positivity of `log2Plus x`. -/
theorem log2Plus_pos (x : ℝ) : 0 < log2Plus x :=
  lt_of_lt_of_le zero_lt_one (one_le_log2Plus x)

/-- `Real.logb 2 x` is bounded above by `log2Plus x`. -/
theorem logb_le_log2Plus (x : ℝ) : Real.logb 2 x ≤ log2Plus x :=
  le_max_right 1 (Real.logb 2 x)

/-- Monotonicity of `log2Plus` on `(0, ∞)`. -/
theorem log2Plus_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2Plus x ≤ log2Plus y :=
  max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two hx hxy)

/-- Evaluation of `log2Plus` at `2`. -/
@[simp]
theorem log2Plus_two : log2Plus 2 = 1 := by
  rw [log2Plus_def, Real.logb_self_eq_one one_lt_two, max_self]

/-- Ratio `d (k + 1) / ∑ i ≤ k, d i` minimized to select the non-asymptotic stopping index. -/
noncomputable def distRatio (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  d (k + 1) / ∑ i ∈ range (k + 1), d i

/-- Definitional unfolding of `distRatio`. -/
theorem distRatio_def (d : ℕ → ℝ) (k : ℕ) :
    distRatio d k = d (k + 1) / ∑ i ∈ range (k + 1), d i := by
  rw [distRatio]

/-- Stopping index `t ≤ n` minimizing `distRatio d k` over `k ∈ {0, ..., n}`. -/
noncomputable def minRatioStep (d : ℕ → ℝ) (n : ℕ) : ℕ :=
  Classical.choose (exists_mem_eq_inf' (nonempty_range_add_one (n := n)) (distRatio d))

private lemma minRatioStep_mem_range (d : ℕ → ℝ) (n : ℕ) :
    minRatioStep d n ∈ range (n + 1) :=
  (Classical.choose_spec (exists_mem_eq_inf' (nonempty_range_add_one (n := n)) (distRatio d))).1

/-- The stopping index `minRatioStep d n` lies in `{0, ..., n}`. -/
theorem minRatioStep_le (d : ℕ → ℝ) (n : ℕ) : minRatioStep d n ≤ n :=
  Nat.lt_succ_iff.mp (mem_range.mp (minRatioStep_mem_range d n))

/-- `distRatio d (minRatioStep d n)` equals the finitary infimum of `distRatio d` over
`range (n + 1)`. -/
theorem distRatio_minRatioStep_eq_inf' (d : ℕ → ℝ) (n : ℕ) :
    distRatio d (minRatioStep d n) =
      (range (n + 1)).inf' nonempty_range_add_one (distRatio d) :=
  ((Classical.choose_spec
    (exists_mem_eq_inf' (nonempty_range_add_one (n := n)) (distRatio d))).2).symm

/-- `minRatioStep d n` minimizes `distRatio d k` over all `k ≤ n`. -/
theorem distRatio_minRatioStep_le (d : ℕ → ℝ) (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    distRatio d (minRatioStep d n) ≤ distRatio d k := by
  rw [distRatio_minRatioStep_eq_inf']
  exact inf'_le (distRatio d) (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Enlarging the horizon `m ≤ n` can only decrease `distRatio d (minRatioStep d ·)`. -/
theorem distRatio_minRatioStep_anti (d : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    distRatio d (minRatioStep d n) ≤ distRatio d (minRatioStep d m) :=
  distRatio_minRatioStep_le d n ((minRatioStep_le d m).trans hmn)

/-! ### Minimum-ratio bound for monotone sequences -/

/-- Pairwise monotonicity on `{0, ..., N + 1}` from one-step monotonicity on `{0, ..., N}`. -/
private lemma le_of_step_mono {d : ℕ → ℝ} {N : ℕ} (hmono : ∀ k ≤ N, d k ≤ d (k + 1)) :
    ∀ {j k : ℕ}, j ≤ k → k ≤ N + 1 → d j ≤ d k := by
  intro j k hjk hkN
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.le_zero.mp hjk
    subst hj0
    exact le_rfl
  | succ m ih =>
    rcases Nat.of_le_succ hjk with hjm | rfl
    · have hmN : m ≤ N := Nat.succ_le_succ_iff.mp hkN
      exact (ih hjm (Nat.le_succ_of_le hmN)).trans (hmono m hmN)
    · exact le_rfl

/-- Strong-induction core for `distRatio_minRatioStep_le_four_mul_log2Plus` indexed by
`m = ⌈log2Plus (d (N + 1) / d 0)⌉₊`. -/
private lemma distRatio_minRatioStep_le_aux (m : ℕ) :
    ∀ {d : ℕ → ℝ} {N : ℕ},
      0 < d 0 →
      (∀ k ≤ N, d k ≤ d (k + 1)) →
      2 * Real.logb 2 (d (N + 1) / d 0) ≤ (N : ℝ) + 1 →
      ⌈log2Plus (d (N + 1) / d 0)⌉₊ = m →
      distRatio d (minRatioStep d N) ≤
        4 * log2Plus (d (N + 1) / d 0) / ((N : ℝ) + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d N hd₀ hmono hN hm
    set L : ℝ := log2Plus (d (N + 1) / d 0)
    have hd_mono : ∀ {j k : ℕ}, j ≤ k → k ≤ N + 1 → d j ≤ d k := le_of_step_mono hmono
    have hdN1_ge : d 0 ≤ d (N + 1) := hd_mono (Nat.zero_le _) le_rfl
    have hdN1_pos : 0 < d (N + 1) := lt_of_lt_of_le hd₀ hdN1_ge
    have hdiv_pos : 0 < d (N + 1) / d 0 := div_pos hdN1_pos hd₀
    have hL_ge_one : 1 ≤ L := one_le_log2Plus _
    have hL_pos : 0 < L := log2Plus_pos _
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    rcases le_or_gt L 2 with hL_le | hL_gt
    · -- Base case: `L ≤ 2`, hence `d (N + 1) ≤ 4 * d 0`.
      have hlog_le : Real.logb 2 (d (N + 1) / d 0) ≤ 2 :=
        (logb_le_log2Plus _).trans hL_le
      have hrpow : d (N + 1) / d 0 ≤ (2 : ℝ) ^ (2 : ℝ) :=
        (Real.logb_le_iff_le_rpow one_lt_two hdiv_pos).mp hlog_le
      have hfour : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [hfour] at hrpow
      have hdN1_le : d (N + 1) ≤ 4 * d 0 := (div_le_iff₀ hd₀).mp hrpow
      have hsum_ge : ((N : ℝ) + 1) * d 0 ≤ ∑ k ∈ range (N + 1), d k := by
        calc ((N : ℝ) + 1) * d 0
            = ∑ _k ∈ range (N + 1), d 0 := by
              rw [sum_const, card_range, nsmul_eq_mul]
              push_cast
              rfl
          _ ≤ ∑ k ∈ range (N + 1), d k :=
              sum_le_sum fun k hk ↦
                hd_mono (Nat.zero_le k) (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      have hsum_pos : 0 < ((N : ℝ) + 1) * d 0 := mul_pos hN1_pos hd₀
      calc distRatio d (minRatioStep d N)
          ≤ distRatio d N := distRatio_minRatioStep_le d N le_rfl
        _ = d (N + 1) / ∑ k ∈ range (N + 1), d k := distRatio_def d N
        _ ≤ d (N + 1) / (((N : ℝ) + 1) * d 0) :=
            div_le_div_of_nonneg_left hdN1_pos.le hsum_pos hsum_ge
        _ ≤ (4 * d 0) / (((N : ℝ) + 1) * d 0) :=
            div_le_div_of_nonneg_right hdN1_le hsum_pos.le
        _ = 4 / ((N : ℝ) + 1) := by field_simp [hd₀.ne', hN1_pos.ne']
        _ ≤ 4 * L / ((N : ℝ) + 1) := by
            refine div_le_div_of_nonneg_right ?_ hN1_pos.le
            linarith
    · -- Inductive case: `2 < L`, so `L = Real.logb 2 (d (N + 1) / d 0)`.
      have hL_eq : L = Real.logb 2 (d (N + 1) / d 0) := by
        have hmax : L = 1 ∨ L = Real.logb 2 (d (N + 1) / d 0) := max_choice 1 _
        rcases hmax with h1 | h2
        · linarith
        · exact h2
      have h2L_le : 2 * L ≤ (N : ℝ) + 1 := by rwa [← hL_eq] at hN
      have hratio_ge_two : 2 ≤ ((N : ℝ) + 1) / L := (le_div_iff₀ hL_pos).mpr h2L_le
      set x : ℝ := ((N : ℝ) + 1) - ((N : ℝ) + 1) / L
      have hx_factor : x = ((N : ℝ) + 1) * ((L - 1) / L) := by
        dsimp [x]
        field_simp [hL_pos.ne']
      have hL_sub_pos : 0 < L - 1 := by linarith
      have hx_ge : 2 * (L - 1) ≤ x := by
        have hfrac_nn : 0 ≤ (L - 1) / L := div_nonneg hL_sub_pos.le hL_pos.le
        have hmul := mul_le_mul_of_nonneg_right h2L_le hfrac_nn
        have hident : 2 * L * ((L - 1) / L) = 2 * (L - 1) := by
          field_simp [hL_pos.ne']
        rw [hident] at hmul
        rwa [hx_factor]
      have hx_gt_two : 2 < x := by linarith
      have hx_nonneg : 0 ≤ x := by linarith
      have hx_le_N : x ≤ (N : ℝ) := by
        dsimp [x]
        linarith
      set n' : ℕ := ⌈x⌉₊
      have hx_le_n' : x ≤ (n' : ℝ) := Nat.le_ceil x
      have hn'_lt_add_one : (n' : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
      have hn'_le_N : n' ≤ N := Nat.ceil_le.mpr hx_le_N
      have hn'_pos_real : (2 : ℝ) < (n' : ℝ) := lt_of_lt_of_le hx_gt_two hx_le_n'
      have hn'_ge_one : 1 ≤ n' := by
        have h0 : (0 : ℝ) < (n' : ℝ) := by linarith
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp h0)
      rcases le_or_gt ((1 / 2 : ℝ) * d (N + 1)) (d n') with hd_ge | hd_lt
      · -- Subcase A: `d n' ≥ (1 / 2) * d (N + 1)`, bound `distRatio d N` directly.
        have hsub_sub : Finset.Ico n' (N + 1) ⊆ range (N + 1) := fun k hk ↦
          mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hd_nonneg : ∀ k ∈ range (N + 1), 0 ≤ d k := fun k hk ↦
          (lt_of_lt_of_le hd₀
            (hd_mono (Nat.zero_le k)
              (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk))))).le
        have hIco_le_sum : ∑ k ∈ Finset.Ico n' (N + 1), d k ≤ ∑ k ∈ range (N + 1), d k :=
          sum_le_sum_of_subset_of_nonneg hsub_sub fun k hk _ ↦ hd_nonneg k hk
        have hconst_le_Ico :
            ((N : ℝ) + 1 - (n' : ℝ)) * ((1 / 2 : ℝ) * d (N + 1)) ≤
              ∑ k ∈ Finset.Ico n' (N + 1), d k := by
          have hcard :
              ∑ _k ∈ Finset.Ico n' (N + 1), (1 / 2 : ℝ) * d (N + 1) =
                ((N : ℝ) + 1 - (n' : ℝ)) * ((1 / 2 : ℝ) * d (N + 1)) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul,
              Nat.cast_sub (Nat.le_succ_of_le hn'_le_N)]
            push_cast
            rfl
          rw [← hcard]
          exact sum_le_sum fun k hk ↦
            hd_ge.trans (hd_mono (Finset.mem_Ico.mp hk).1 (Nat.le_of_lt (Finset.mem_Ico.mp hk).2))
        have hgap : ((N : ℝ) + 1) / (2 * L) ≤ (N : ℝ) + 1 - (n' : ℝ) := by
          have h1 : ((N : ℝ) + 1) / L - 1 < (N : ℝ) + 1 - (n' : ℝ) := by
            dsimp [x] at hn'_lt_add_one
            linarith
          have h2 : ((N : ℝ) + 1) / (2 * L) ≤ ((N : ℝ) + 1) / L - 1 := by
            have hrew : ((N : ℝ) + 1) / (2 * L) = (((N : ℝ) + 1) / L) / 2 := by ring
            rw [hrew]
            linarith
          exact h2.trans h1.le
        have hsum_lower :
            ((N : ℝ) + 1) / (4 * L) * d (N + 1) ≤ ∑ k ∈ range (N + 1), d k := by
          have hmul :=
            mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ (1 / 2 : ℝ) * d (N + 1))
          have hlhs :
              ((N : ℝ) + 1) / (2 * L) * ((1 / 2 : ℝ) * d (N + 1)) =
                ((N : ℝ) + 1) / (4 * L) * d (N + 1) := by ring
          rw [hlhs] at hmul
          exact (hmul.trans hconst_le_Ico).trans hIco_le_sum
        have hlower_pos : 0 < ((N : ℝ) + 1) / (4 * L) * d (N + 1) := by positivity
        calc distRatio d (minRatioStep d N)
            ≤ distRatio d N := distRatio_minRatioStep_le d N le_rfl
          _ = d (N + 1) / ∑ k ∈ range (N + 1), d k := distRatio_def d N
          _ ≤ d (N + 1) / (((N : ℝ) + 1) / (4 * L) * d (N + 1)) :=
              div_le_div_of_nonneg_left hdN1_pos.le hlower_pos hsum_lower
          _ = 4 * L / ((N : ℝ) + 1) := by
              field_simp [hdN1_pos.ne', hN1_pos.ne', hL_pos.ne']
      · -- Subcase B: `d n' < (1 / 2) * d (N + 1)`, apply IH at `M = n' - 1`.
        set M : ℕ := n' - 1
        have hM_succ : M + 1 = n' := Nat.sub_add_cancel hn'_ge_one
        have hM_le_N : M ≤ N := (Nat.sub_le n' 1).trans hn'_le_N
        have hM_cast : (M : ℝ) + 1 = (n' : ℝ) := by exact_mod_cast hM_succ
        have hdn'_pos : 0 < d n' :=
          lt_of_lt_of_le hd₀ (hd_mono (Nat.zero_le n') (Nat.le_succ_of_le hn'_le_N))
        have hdn'_div_pos : 0 < d n' / d 0 := div_pos hdn'_pos hd₀
        have hdiv_lt : d n' / d 0 < (2⁻¹ : ℝ) * (d (N + 1) / d 0) := by
          have h := div_lt_div_of_pos_right hd_lt hd₀
          have hr : (1 / 2 : ℝ) * d (N + 1) / d 0 = (2⁻¹ : ℝ) * (d (N + 1) / d 0) := by ring
          rwa [hr] at h
        have hlog_half :
            Real.logb 2 ((2⁻¹ : ℝ) * (d (N + 1) / d 0)) = L - 1 := by
          rw [Real.logb_mul (by norm_num) hdiv_pos.ne', Real.logb_inv,
            Real.logb_self_eq_one one_lt_two, ← hL_eq]
          ring
        have hlog_n'_lt : Real.logb 2 (d n' / d 0) < L - 1 := by
          calc Real.logb 2 (d n' / d 0)
              < Real.logb 2 ((2⁻¹ : ℝ) * (d (N + 1) / d 0)) :=
                Real.logb_lt_logb one_lt_two hdn'_div_pos hdiv_lt
            _ = L - 1 := hlog_half
        have hL'_le : log2Plus (d n' / d 0) ≤ L - 1 :=
          max_le (by linarith) hlog_n'_lt.le
        set m' : ℕ := ⌈log2Plus (d (M + 1) / d 0)⌉₊
        have hm'_lt : m' < m := by
          have hm'_eq : m' = ⌈log2Plus (d n' / d 0)⌉₊ := by dsimp [m']; rw [hM_succ]
          have hcast_lt : (m' : ℝ) < (m : ℝ) := by
            rw [hm'_eq, ← hm]
            calc (⌈log2Plus (d n' / d 0)⌉₊ : ℝ)
                < log2Plus (d n' / d 0) + 1 :=
                  Nat.ceil_lt_add_one (log2Plus_pos _).le
              _ ≤ (L - 1) + 1 := by linarith
              _ = L := by ring
              _ ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
          exact Nat.cast_lt.mp hcast_lt
        have hM_mono : ∀ k ≤ M, d k ≤ d (k + 1) := fun k hk ↦ hmono k (hk.trans hM_le_N)
        have hM_horizon : 2 * Real.logb 2 (d (M + 1) / d 0) ≤ (M : ℝ) + 1 := by
          rw [hM_succ, hM_cast]
          linarith [hx_ge, hx_le_n']
        have hih := ih m' hm'_lt hd₀ hM_mono hM_horizon rfl
        rw [hM_succ, hM_cast] at hih
        have hx_pos : 0 < x := by linarith
        have hratio_step :
            4 * log2Plus (d n' / d 0) / (n' : ℝ) ≤ 4 * L / ((N : ℝ) + 1) := by
          calc 4 * log2Plus (d n' / d 0) / (n' : ℝ)
              ≤ 4 * (L - 1) / (n' : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                linarith
            _ ≤ 4 * (L - 1) / x :=
                div_le_div_of_nonneg_left (by positivity) hx_pos hx_le_n'
            _ = 4 * L / ((N : ℝ) + 1) := by
                rw [hx_factor]
                field_simp [hL_sub_pos.ne', hL_pos.ne', hN1_pos.ne']
        exact (distRatio_minRatioStep_anti d hM_le_N).trans (hih.trans hratio_step)

/-- **Minimum-ratio bound for monotone sequences**: if `0 < d 0`, `d k ≤ d (k + 1)` for all
`k ≤ N`, and `2 * Real.logb 2 (d (N + 1) / d 0) ≤ N + 1`, then
`distRatio d (minRatioStep d N) ≤ 4 * log2Plus (d (N + 1) / d 0) / (N + 1)`. -/
theorem distRatio_minRatioStep_le_four_mul_log2Plus {d : ℕ → ℝ} {N : ℕ}
    (hd₀ : 0 < d 0) (hmono : ∀ k ≤ N, d k ≤ d (k + 1))
    (hN : 2 * Real.logb 2 (d (N + 1) / d 0) ≤ (N : ℝ) + 1) :
    distRatio d (minRatioStep d N) ≤
      4 * log2Plus (d (N + 1) / d 0) / ((N : ℝ) + 1) :=
  distRatio_minRatioStep_le_aux ⌈log2Plus (d (N + 1) / d 0)⌉₊ hd₀ hmono hN rfl

/-- Finitary-infimum formulation of `distRatio_minRatioStep_le_four_mul_log2Plus`. -/
theorem inf'_distRatio_le_four_mul_log2Plus {d : ℕ → ℝ} {N : ℕ}
    (hd₀ : 0 < d 0) (hmono : ∀ k ≤ N, d k ≤ d (k + 1))
    (hN : 2 * Real.logb 2 (d (N + 1) / d 0) ≤ (N : ℝ) + 1) :
    (range (N + 1)).inf' nonempty_range_add_one (distRatio d) ≤
      4 * log2Plus (d (N + 1) / d 0) / ((N : ℝ) + 1) := by
  rw [← distRatio_minRatioStep_eq_inf']
  exact distRatio_minRatioStep_le_four_mul_log2Plus hd₀ hmono hN

/-- Global-monotonicity specialization of `distRatio_minRatioStep_le_four_mul_log2Plus`. -/
theorem distRatio_minRatioStep_le_four_mul_log2Plus_of_monotone {d : ℕ → ℝ} {N : ℕ}
    (hd₀ : 0 < d 0) (hmono : Monotone d)
    (hN : 2 * Real.logb 2 (d (N + 1) / d 0) ≤ (N : ℝ) + 1) :
    distRatio d (minRatioStep d N) ≤
      4 * log2Plus (d (N + 1) / d 0) / ((N : ℝ) + 1) :=
  distRatio_minRatioStep_le_four_mul_log2Plus hd₀ (fun k _ ↦ hmono (Nat.le_succ k)) hN

/-! ### Non-asymptotic convergence with regularized AdaGrad-Norm stepsize -/

section RegularizedNonAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `g x₀ = 0` is a Hilbert subgradient of `f` at `x₀`, `f x₀ ≤ f xStar`. -/
private lemma sub_nonpos_of_subgrad_zero {f : E → ℝ} {g : E → E} {x₀ xStar : E}
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x) (hg0 : g x₀ = 0) :
    f x₀ - f xStar ≤ 0 := by
  have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg x₀) xStar
  rw [hg0, inner_zero_left, add_zero] at hsub
  linarith

/-- Per-horizon data-dependent suboptimality bound for `daRegAvgIterate` at an arbitrary index `t`
in terms of `distRatio (daRegDistBound g G x₀ d₀) t`. -/
theorem daRegAvgIterate_suboptimality_le_sqrt_add
    {f : E → ℝ} {g : E → E} {G : ℝ≥0} {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f) (hG : 0 < (G : ℝ))
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (t : ℕ) :
    f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
      4 * distRatio (daRegDistBound g (G : ℝ) x₀ d₀) t * ‖x₀ - xStar‖ *
        Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖daRegGrad g (G : ℝ) x₀ d₀ k‖ ^ 2) := by
  classical
  set d := daRegDistBound g (G : ℝ) x₀ d₀
  set gk := daRegGrad g (G : ℝ) x₀ d₀
  set γ := daRegStepSize g (G : ℝ) x₀ d₀
  have hd_pos : ∀ k, 0 < d k := daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos
  have hsum_d_pos : 0 < ∑ k ∈ range (t + 1), d k :=
    sum_pos (fun k _ ↦ hd_pos k) nonempty_range_add_one
  have hratio_nn : 0 ≤ distRatio d t := by
    rw [distRatio_def]
    exact div_nonneg (hd_pos (t + 1)).le hsum_d_pos.le
  rw [daRegAvgIterate_def]
  split_ifs with hg0
  · refine (sub_nonpos_of_subgrad_zero hg hg0).trans ?_
    positivity [norm_nonneg (x₀ - xStar), Real.sqrt_nonneg
      ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2)]
  · have hjensen :=
      f_weightedAvg_sub_le hf (x := daRegIterate g (G : ℝ) x₀ d₀) (w := d) (fStar := f xStar)
        (n := t) (fun k _ ↦ (hd_pos k).le) hsum_d_pos
    have hcomb :=
      sum_daRegDistBound_mul_suboptimality_le (f := f) (g := g) hG hmin hg hd₀_pos hd₀ t
    have hgk_le : ∀ k, ‖gk k‖ ≤ (G : ℝ) := fun k ↦ by
      rw [ show gk k = daRegGrad g (G : ℝ) x₀ d₀ k from rfl, daRegGrad_def]
      exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
    have hγ_sum_eq :
        ∑ k ∈ range (t + 1), γ k * ‖gk k‖ ^ 2 =
          ∑ k ∈ range (t + 1),
            ‖gk k‖ ^ 2 / Real.sqrt ((G : ℝ) ^ 2 + ∑ i ∈ range k, ‖gk i‖ ^ 2) := by
      refine sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero =>
        change daRegStepSize g (G : ℝ) x₀ d₀ 0 * ‖gk 0‖ ^ 2 = _
        rw [daRegStepSize_zero]
        simp [Real.sqrt_sq hG.le, div_eq_inv_mul]
      | succ m =>
        change daRegStepSize g (G : ℝ) x₀ d₀ (m + 1) * ‖gk (m + 1)‖ ^ 2 = _
        rw [daRegStepSize_succ, div_eq_inv_mul]
    have hγ_sum_le :
        ∑ k ∈ range (t + 1), γ k * ‖gk k‖ ^ 2 ≤
          2 * Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) := by
      rw [hγ_sum_eq]
      calc ∑ k ∈ range (t + 1),
            ‖gk k‖ ^ 2 / Real.sqrt ((G : ℝ) ^ 2 + ∑ i ∈ range k, ‖gk i‖ ^ 2)
          ≤ 2 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) :=
            sum_norm_sq_div_sqrt_add_le hgk_le t
        _ ≤ 2 * Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
            linarith [sq_nonneg (G : ℝ)]
    have hDd_nn : 0 ≤ ‖x₀ - xStar‖ * d (t + 1) :=
      mul_nonneg (norm_nonneg _) (hd_pos (t + 1)).le
    have htot_sum :
        ∑ k ∈ range (t + 1), d k * (f (daRegIterate g (G : ℝ) x₀ d₀ k) - f xStar) ≤
          4 * ‖x₀ - xStar‖ * d (t + 1) *
            Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hγ_sum_le hDd_nn
      linarith
    calc f ((∑ k ∈ range (t + 1), d k)⁻¹ •
            ∑ k ∈ range (t + 1), d k • daRegIterate g (G : ℝ) x₀ d₀ k) - f xStar
        ≤ (∑ k ∈ range (t + 1), d k)⁻¹ *
            ∑ k ∈ range (t + 1), d k * (f (daRegIterate g (G : ℝ) x₀ d₀ k) - f xStar) := hjensen
      _ ≤ (∑ k ∈ range (t + 1), d k)⁻¹ *
            (4 * ‖x₀ - xStar‖ * d (t + 1) *
              Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hsum_d_pos.le)
      _ = 4 * distRatio d t * ‖x₀ - xStar‖ *
            Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) := by
          rw [distRatio_def]
          ring

/-- Per-horizon worst-case suboptimality bound for `daRegAvgIterate` at an arbitrary index `t` in
terms of `distRatio (daRegDistBound g G x₀ d₀) t` with exact constant `4`. -/
theorem daRegAvgIterate_suboptimality_le_mul_sqrt
    {f : E → ℝ} {g : E → E} {G : ℝ≥0} {x₀ xStar : E} {d₀ : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f) (hG : 0 < (G : ℝ))
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖) (t : ℕ) :
    f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
      4 * distRatio (daRegDistBound g (G : ℝ) x₀ d₀) t * ‖x₀ - xStar‖ *
        (G : ℝ) * Real.sqrt ((t : ℝ) + 1) := by
  classical
  set d := daRegDistBound g (G : ℝ) x₀ d₀
  set gk := daRegGrad g (G : ℝ) x₀ d₀
  set γ := daRegStepSize g (G : ℝ) x₀ d₀
  have hd_pos : ∀ k, 0 < d k := daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos
  have hsum_d_pos : 0 < ∑ k ∈ range (t + 1), d k :=
    sum_pos (fun k _ ↦ hd_pos k) nonempty_range_add_one
  have hratio_nn : 0 ≤ distRatio d t := by
    rw [distRatio_def]
    exact div_nonneg (hd_pos (t + 1)).le hsum_d_pos.le
  rw [daRegAvgIterate_def]
  split_ifs with hg0
  · refine (sub_nonpos_of_subgrad_zero hg hg0).trans ?_
    positivity [norm_nonneg (x₀ - xStar), Real.sqrt_nonneg ((t : ℝ) + 1)]
  · have hjensen :=
      f_weightedAvg_sub_le hf (x := daRegIterate g (G : ℝ) x₀ d₀) (w := d) (fStar := f xStar)
        (n := t) (fun k _ ↦ (hd_pos k).le) hsum_d_pos
    have hcomb :=
      sum_daRegDistBound_mul_suboptimality_le (f := f) (g := g) hG hmin hg hd₀_pos hd₀ t
    have hgk_le : ∀ k, ‖gk k‖ ≤ (G : ℝ) := fun k ↦ by
      rw [show gk k = daRegGrad g (G : ℝ) x₀ d₀ k from rfl, daRegGrad_def]
      exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
    have hfactor := two_div_daRegStepSize_add_sum_le hG hgk_le t
    have htwo_div :
        2 / γ (t + 1) =
          2 * Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) := by
      change 2 / daRegStepSize g (G : ℝ) x₀ d₀ (t + 1) = _
      rw [daRegStepSize_succ, div_inv_eq_mul]
    rw [htwo_div] at hfactor
    have hDd_nn : 0 ≤ ‖x₀ - xStar‖ * d (t + 1) :=
      mul_nonneg (norm_nonneg _) (hd_pos (t + 1)).le
    have htot_sum :
        ∑ k ∈ range (t + 1), d k * (f (daRegIterate g (G : ℝ) x₀ d₀ k) - f xStar) ≤
          4 * ‖x₀ - xStar‖ * d (t + 1) * (G : ℝ) * Real.sqrt ((t : ℝ) + 1) := by
      have hm := mul_le_mul_of_nonneg_left hfactor hDd_nn
      linarith
    calc f ((∑ k ∈ range (t + 1), d k)⁻¹ •
            ∑ k ∈ range (t + 1), d k • daRegIterate g (G : ℝ) x₀ d₀ k) - f xStar
        ≤ (∑ k ∈ range (t + 1), d k)⁻¹ *
            ∑ k ∈ range (t + 1), d k * (f (daRegIterate g (G : ℝ) x₀ d₀ k) - f xStar) := hjensen
      _ ≤ (∑ k ∈ range (t + 1), d k)⁻¹ *
            (4 * ‖x₀ - xStar‖ * d (t + 1) * (G : ℝ) * Real.sqrt ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hsum_d_pos.le)
      _ = 4 * distRatio d t * ‖x₀ - xStar‖ * (G : ℝ) * Real.sqrt ((t : ℝ) + 1) := by
          rw [distRatio_def]
          ring

/-- Data-dependent non-asymptotic suboptimality bound for Dual Averaging with regularized
AdaGrad-Norm stepsize at the minimum-ratio stopping index `t = minRatioStep d n`:
`f (xHat_t) - f xStar ≤ 16 * (log2Plus (d_{n+1} / d₀) / (n + 1)) * ‖x₀ - xStar‖ *
√(G ^ 2 + ∑ k ≤ t, ‖g_k‖ ^ 2)`. -/
theorem daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add
    {f : E → ℝ} {g : E → E} {G : ℝ≥0} {x₀ xStar : E} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    let d := daRegDistBound g (G : ℝ) x₀ d₀
    let t := minRatioStep d n
    f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
      16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
        Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖daRegGrad g (G : ℝ) x₀ d₀ k‖ ^ 2) := by
  intro d t
  rcases eq_or_lt_of_le (G : ℝ≥0).coe_nonneg with hG0 | hG
  · have hg0_norm : ‖g x₀‖ ≤ 0 := by
      simpa [← hG0] using norm_subgrad_le_of_lipschitzWith hlip (hg x₀)
    have hg0 : g x₀ = 0 := norm_le_zero_iff.mp hg0_norm
    have havg : daRegAvgIterate g (G : ℝ) x₀ d₀ t = x₀ := by
      rw [daRegAvgIterate_def]; simp [hg0]
    rw [havg]
    refine (sub_nonpos_of_subgrad_zero hg hg0).trans ?_
    have hpos : 0 < log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1) :=
      div_pos (log2Plus_pos _) (by positivity)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpos.le) (norm_nonneg _))
      (Real.sqrt_nonneg _)
  · have hd0_eq : d 0 = d₀ := daRegDistBound_zero g (G : ℝ) x₀ d₀
    have hd0_pos' : 0 < d 0 := hd0_eq ▸ hd₀_pos
    have hd_le_D : d (n + 1) ≤ ‖x₀ - xStar‖ :=
      daRegDistBound_le_dist hG hmin hg hd₀_pos hd₀ (n + 1)
    have hd_div_pos : 0 < d (n + 1) / d₀ :=
      div_pos (daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos (n + 1)) hd₀_pos
    have hlog_le : Real.logb 2 (d (n + 1) / d 0) ≤ Real.logb 2 (‖x₀ - xStar‖ / d₀) := by
      rw [hd0_eq]
      exact Real.logb_le_logb_of_le one_lt_two hd_div_pos
        (div_le_div_of_nonneg_right hd_le_D hd₀_pos.le)
    have hn1 : 2 * Real.logb 2 (d (n + 1) / d 0) ≤ (n : ℝ) + 1 := by linarith
    have hratio :=
      distRatio_minRatioStep_le_four_mul_log2Plus hd0_pos'
        (fun k _ ↦ daRegDistBound_le_succ g (G : ℝ) x₀ d₀ k) hn1
    rw [hd0_eq] at hratio
    have hstep :=
      daRegAvgIterate_suboptimality_le_sqrt_add hf hlip hG hmin hg hd₀_pos hd₀ t
    set S := Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖daRegGrad g (G : ℝ) x₀ d₀ k‖ ^ 2)
    have hnonneg : 0 ≤ ‖x₀ - xStar‖ * S := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    calc f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar
        ≤ 4 * distRatio d t * (‖x₀ - xStar‖ * S) := by linarith
      _ ≤ 4 * (4 * log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * (‖x₀ - xStar‖ * S) := by
            refine mul_le_mul_of_nonneg_right ?_ hnonneg
            linarith
      _ = 16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ * S := by ring

/-- **Worst-case non-asymptotic convergence rate for Dual Averaging with regularized stepsize**:
when `2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ n`, returning `daRegAvgIterate` at
`t = minRatioStep (daRegDistBound g G x₀ d₀) n` guarantees
`f (xHat_t) - f xStar ≤ 16 * ‖x₀ - xStar‖ * G * log2Plus (‖x₀ - xStar‖ / d₀) / √(n + 1)`. -/
theorem daRegAvgIterate_minRatioStep_suboptimality_le
    {f : E → ℝ} {g : E → E} {G : ℝ≥0} {x₀ xStar : E} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    let t := minRatioStep (daRegDistBound g (G : ℝ) x₀ d₀) n
    f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
      16 * ‖x₀ - xStar‖ * (G : ℝ) * log2Plus (‖x₀ - xStar‖ / d₀) /
        Real.sqrt ((n : ℝ) + 1) := by
  intro t
  rcases eq_or_lt_of_le (G : ℝ≥0).coe_nonneg with hG0 | hG
  · have hg0_norm : ‖g x₀‖ ≤ 0 := by
      simpa [← hG0] using norm_subgrad_le_of_lipschitzWith hlip (hg x₀)
    have hg0 : g x₀ = 0 := norm_le_zero_iff.mp hg0_norm
    have havg : daRegAvgIterate g (G : ℝ) x₀ d₀ t = x₀ := by
      rw [daRegAvgIterate_def]; simp [hg0]
    rw [havg, ← hG0]
    simpa using sub_nonpos_of_subgrad_zero hg hg0
  · set d := daRegDistBound g (G : ℝ) x₀ d₀
    have hd0_eq : d 0 = d₀ := daRegDistBound_zero g (G : ℝ) x₀ d₀
    have hd0_pos' : 0 < d 0 := hd0_eq ▸ hd₀_pos
    have hd_le_D : d (n + 1) ≤ ‖x₀ - xStar‖ :=
      daRegDistBound_le_dist hG hmin hg hd₀_pos hd₀ (n + 1)
    have hd_div_pos : 0 < d (n + 1) / d₀ :=
      div_pos (daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos (n + 1)) hd₀_pos
    have hdiv_le : d (n + 1) / d₀ ≤ ‖x₀ - xStar‖ / d₀ :=
      div_le_div_of_nonneg_right hd_le_D hd₀_pos.le
    have hlog_le : Real.logb 2 (d (n + 1) / d 0) ≤ Real.logb 2 (‖x₀ - xStar‖ / d₀) := by
      rw [hd0_eq]
      exact Real.logb_le_logb_of_le one_lt_two hd_div_pos hdiv_le
    have hn1 : 2 * Real.logb 2 (d (n + 1) / d 0) ≤ (n : ℝ) + 1 := by linarith
    have hratio : distRatio d t ≤ 4 * log2Plus (‖x₀ - xStar‖ / d₀) / ((n : ℝ) + 1) := by
      have hr :=
        distRatio_minRatioStep_le_four_mul_log2Plus hd0_pos'
          (fun k _ ↦ daRegDistBound_le_succ g (G : ℝ) x₀ d₀ k) hn1
      rw [hd0_eq] at hr
      refine hr.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (log2Plus_mono hd_div_pos hdiv_le) (by norm_num)
    have ht_le_n : (t : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have ht : t ≤ n := minRatioStep_le d n
      exact_mod_cast Nat.succ_le_succ ht
    have hsqrt_le : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt ht_le_n
    have hstep :=
      daRegAvgIterate_suboptimality_le_mul_sqrt hf hlip hG hmin hg hd₀_pos hd₀ t
    have hratio_nn : 0 ≤ distRatio d t := by
      rw [distRatio_def]
      exact div_nonneg (daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos (t + 1)).le
        (sum_pos (fun k _ ↦ daRegDistBound_pos g (G : ℝ) x₀ hd₀_pos k) nonempty_range_add_one).le
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
    calc f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar
        ≤ 4 * distRatio d t * ‖x₀ - xStar‖ * (G : ℝ) * Real.sqrt ((t : ℝ) + 1) := hstep
      _ ≤ 4 * distRatio d t * ‖x₀ - xStar‖ * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity [norm_nonneg (x₀ - xStar)])
      _ ≤ 4 * (4 * log2Plus (‖x₀ - xStar‖ / d₀) / ((n : ℝ) + 1)) *
            (‖x₀ - xStar‖ * (G : ℝ) * Real.sqrt ((n : ℝ) + 1)) := by
          have hnonneg : 0 ≤ ‖x₀ - xStar‖ * (G : ℝ) * Real.sqrt ((n : ℝ) + 1) := by
            positivity [norm_nonneg (x₀ - xStar)]
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 4))
            hnonneg
          linarith
      _ = 16 * ‖x₀ - xStar‖ * (G : ℝ) * log2Plus (‖x₀ - xStar‖ / d₀) /
            Real.sqrt ((n : ℝ) + 1) := by
          have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
          field_simp [hn1_pos.ne', hsqrt_pos.ne']
          rw [hsq]
          ring

/-- **Finite-dimensional Euclidean non-asymptotic convergence of Dual Averaging with regularized
stepsize**: on `EuclideanSpace ℝ (Fin p)`, every globally convex `G`-Lipschitz function `f` with
minimizer `xStar`, `0 < d₀ ≤ ‖x₀ - xStar‖`, and `2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ n` admits a
subgradient selector achieving both the repaired data-dependent bound and the worst-case
`16 * D * G * log2Plus (D / d₀) / √(n + 1)` non-asymptotic bound at `minRatioStep`. -/
theorem exists_daRegAvgIterate_minRatioStep_suboptimality_le_euclidean {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {G : ℝ≥0}
    {x₀ xStar : EuclideanSpace ℝ (Fin p)} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    ∃ g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p),
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      let d := daRegDistBound g (G : ℝ) x₀ d₀
      let t := minRatioStep d n
      f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
          16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            Real.sqrt ((G : ℝ) ^ 2 + ∑ k ∈ range (t + 1), ‖daRegGrad g (G : ℝ) x₀ d₀ k‖ ^ 2) ∧
        f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar ≤
          16 * ‖x₀ - xStar‖ * (G : ℝ) * log2Plus (‖x₀ - xStar‖ / d₀) /
            Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨g, hg⟩ := exists_subgrad_selector hf
  exact ⟨g, hg,
    daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add hf hlip hmin hg hd₀_pos hd₀ hn,
    daRegAvgIterate_minRatioStep_suboptimality_le hf hlip hmin hg hd₀_pos hd₀ hn⟩

end RegularizedNonAsymptotic

/-! ### Counterexample to the unregularized intermediate square-root expression -/

section Counterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def ceObj (x : E2) : ℝ :=
  max ‖x‖ (1000000 * (‖x‖ - 10))

private noncomputable def ceSubgrad (x : E2) : E2 :=
  if x = 0 then 0
  else if ‖x‖ ≤ 10000000 / 999999 then ‖x‖⁻¹ • x
  else (1000000 * ‖x‖⁻¹) • x

private lemma convexOn_ceObj : ConvexOn ℝ Set.univ ceObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖
        ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hx1 : ‖x‖ ≤ ceObj x := le_max_left _ _
  have hy1 : ‖y‖ ≤ ceObj y := le_max_left _ _
  have hx2 : 1000000 * (‖x‖ - 10) ≤ ceObj x := le_max_right _ _
  have hy2 : 1000000 * (‖y‖ - 10) ≤ ceObj y := le_max_right _ _
  refine max_le ?_ ?_
  · calc ‖a • x + b • y‖
        ≤ a * ‖x‖ + b * ‖y‖ := hnorm
      _ ≤ a * ceObj x + b * ceObj y :=
          add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
  · have hlin :
        1000000 * (a * ‖x‖ + b * ‖y‖ - 10) =
          a * (1000000 * (‖x‖ - 10)) + b * (1000000 * (‖y‖ - 10)) := by
      calc 1000000 * (a * ‖x‖ + b * ‖y‖ - 10)
          = 1000000 * (a * ‖x‖ + b * ‖y‖ - (a + b) * 10) := by rw [hab, one_mul]
        _ = a * (1000000 * (‖x‖ - 10)) + b * (1000000 * (‖y‖ - 10)) := by ring
    calc 1000000 * (‖a • x + b • y‖ - 10)
        ≤ 1000000 * (a * ‖x‖ + b * ‖y‖ - 10) := by linarith
      _ = a * (1000000 * (‖x‖ - 10)) + b * (1000000 * (‖y‖ - 10)) := hlin
      _ ≤ a * ceObj x + b * ceObj y :=
          add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)

private lemma ceObj_sub_le (x y : E2) : ceObj x - ceObj y ≤ 1000000 * ‖x - y‖ := by
  have hdiff : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hy1 : ‖y‖ ≤ ceObj y := le_max_left _ _
  have hy2 : 1000000 * (‖y‖ - 10) ≤ ceObj y := le_max_right _ _
  have hmax : ceObj x ≤ ceObj y + 1000000 * ‖x - y‖ := by
    refine max_le ?_ ?_ <;> linarith
  linarith

private lemma lipschitzWith_ceObj : LipschitzWith (1000000 : ℝ≥0) ceObj := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  refine abs_sub_le_iff.mpr ⟨ceObj_sub_le x y, ?_⟩
  rw [norm_sub_rev]
  exact ceObj_sub_le y x

private lemma ceObj_zero : ceObj 0 = 0 := by
  simp [ceObj]

private lemma isMinOn_ceObj_zero : IsMinOn ceObj Set.univ 0 := by
  rw [isMinOn_iff]
  intro y _
  rw [ceObj_zero]
  exact (norm_nonneg y).trans (le_max_left _ _)

private lemma ceSubgrad_mem_hilbertSubdiff (x : E2) :
    ceSubgrad x ∈ Optimization.hilbertSubdiff ceObj x := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  dsimp [ceSubgrad]
  split_ifs with hx0 hxr
  · subst hx0
    rw [ceObj_zero, inner_zero_left, zero_add]
    exact (norm_nonneg y).trans (le_max_left _ _)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hfx : ceObj x = ‖x‖ :=
      max_eq_left (by linarith)
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hinv_inner : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪x, y⟫_ℝ
          ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hx_pos.le)
        _ = ‖y‖ := inv_mul_cancel_left₀ hx_pos.ne' ‖y‖
    have hinner : ⟪‖x‖⁻¹ • x, y - x⟫_ℝ = ‖x‖⁻¹ * ⟪x, y⟫_ℝ - ‖x‖ := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      field_simp [hx_pos.ne']
    have hy_le : ‖y‖ ≤ ceObj y := le_max_left _ _
    rw [hfx, hinner]
    linarith
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hfx : ceObj x = 1000000 * (‖x‖ - 10) :=
      max_eq_right (by linarith)
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hinv_inner : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪x, y⟫_ℝ
          ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hx_pos.le)
        _ = ‖y‖ := inv_mul_cancel_left₀ hx_pos.ne' ‖y‖
    have hinner :
        ⟪(1000000 * ‖x‖⁻¹) • x, y - x⟫_ℝ =
          1000000 * (‖x‖⁻¹ * ⟪x, y⟫_ℝ - ‖x‖) := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
      field_simp [hx_pos.ne']
    have hy_le : 1000000 * (‖y‖ - 10) ≤ ceObj y := le_max_right _ _
    rw [hfx, hinner]
    linarith

private lemma ce_stepSize_le (x₀ : E2) (d₀ : ℝ) (k : ℕ) :
    daRegStepSize ceSubgrad 1000000 x₀ d₀ k ≤ (1000000 : ℝ)⁻¹ := by
  induction k with
  | zero => rw [daRegStepSize_zero]
  | succ m ih =>
    exact (daRegStepSize_anti ceSubgrad (by norm_num : (0 : ℝ) < 1000000) x₀ d₀ m).trans ih

private lemma ce_iterate_close_and_grad_unit {x₀ : E2} (hx₀ : ‖x₀‖ = 1) {k : ℕ}
    (hsk : ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) k‖ ≤ 400) :
    ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀‖ ≤ 1 / 10 ∧
      ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ = 1 := by
  have hγ_pos : 0 < daRegStepSize ceSubgrad 1000000 x₀ (1 / 2) k :=
    daRegStepSize_pos ceSubgrad (by norm_num : (0 : ℝ) < 1000000) x₀ (1 / 2) k
  have hγ_le : daRegStepSize ceSubgrad 1000000 x₀ (1 / 2) k ≤ (1000000 : ℝ)⁻¹ :=
    ce_stepSize_le x₀ (1 / 2) k
  have hdiff : ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀‖ ≤ 1 / 10 := by
    rw [daRegIterate_eq, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le]
    have hmul :
        daRegStepSize ceSubgrad 1000000 x₀ (1 / 2) k *
            ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) k‖ ≤
          (1000000 : ℝ)⁻¹ * 400 :=
      mul_le_mul hγ_le hsk (norm_nonneg _) (by positivity)
    linarith
  have hlo : 9 / 10 ≤ ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k‖ := by
    have htri := norm_sub_norm_le x₀ (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k)
    rw [norm_sub_rev, hx₀] at htri
    linarith
  have hhi : ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k‖ ≤ 10000000 / 999999 := by
    have htri := norm_sub_norm_le (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k) x₀
    rw [hx₀] at htri
    linarith
  refine ⟨hdiff, ?_⟩
  rw [daRegGrad_def]
  dsimp [ceSubgrad]
  split_ifs with hz
  · exfalso
    rw [hz, norm_zero] at hlo
    linarith
  · have hpos : 0 < ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 2)` showing that all hypotheses of the
regularized non-asymptotic theorem hold simultaneously while the literal unregularized intermediate
expression `16 * (log2Plus (d_{n+1} / d₀) / (n + 1)) * ‖x₀ - xStar‖ * √(∑ k ≤ t, ‖g_k‖ ^ 2)`
(omitting `G ^ 2 +` under the square root) is strictly smaller than
`f (daRegAvgIterate g G x₀ d₀ t) - f xStar`. -/
theorem exists_counterexample_unregularized_sqrt_nonasymp :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : ℝ≥0) (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (d₀ : ℝ) (n : ℕ),
      ConvexOn ℝ Set.univ f ∧
      LipschitzWith G f ∧
      0 < (G : ℝ) ∧
      IsMinOn f Set.univ xStar ∧
      (∀ x, g x ∈ Optimization.hilbertSubdiff f x) ∧
      0 < d₀ ∧
      d₀ ≤ ‖x₀ - xStar‖ ∧
      2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ) ∧
      let d := daRegDistBound g (G : ℝ) x₀ d₀
      let t := minRatioStep d n
      16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
          Real.sqrt (∑ k ∈ range (t + 1), ‖daRegGrad g (G : ℝ) x₀ d₀ k‖ ^ 2) <
        f (daRegAvgIterate g (G : ℝ) x₀ d₀ t) - f xStar := by
  classical
  let x₀ : E2 := EuclideanSpace.single 0 1
  let G : ℝ≥0 := 1000000
  let d₀ : ℝ := 1 / 2
  let n : ℕ := 400
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_sub : ‖x₀ - (0 : E2)‖ = 1 := by simp [x₀]
  refine ⟨ceObj, ceSubgrad, G, x₀, 0, d₀, n, convexOn_ceObj, lipschitzWith_ceObj, ?_,
    isMinOn_ceObj_zero, ceSubgrad_mem_hilbertSubdiff, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < 1000000
    norm_num
  · change (0 : ℝ) < 1 / 2
    norm_num
  · rw [hx₀_sub]
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  · rw [hx₀_sub]
    have hdiv : (1 : ℝ) / d₀ = 2 := by norm_num [d₀]
    rw [hdiv, Real.logb_self_eq_one one_lt_two]
    change (2 : ℝ) * 1 ≤ 400
    norm_num
  · change
      let d := daRegDistBound ceSubgrad 1000000 x₀ (1 / 2)
      let t := minRatioStep d 400
      16 * (log2Plus (d 401 / (1 / 2)) / ((400 : ℝ) + 1)) * ‖x₀ - (0 : E2)‖ *
          Real.sqrt (∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2) <
        ceObj (daRegAvgIterate ceSubgrad 1000000 x₀ (1 / 2) t) - ceObj 0
    intro d t
    have hd_pos : ∀ k, 0 < d k :=
      daRegDistBound_pos ceSubgrad 1000000 x₀ (by norm_num : (0 : ℝ) < 1 / 2)
    have hd_le_one : ∀ k, d k ≤ 1 := fun k ↦ by
      have h :=
        daRegDistBound_le_dist (f := ceObj) (g := ceSubgrad) (G := 1000000)
          (by norm_num) isMinOn_ceObj_zero ceSubgrad_mem_hilbertSubdiff
          (by norm_num : (0 : ℝ) < 1 / 2) (by rw [hx₀_sub]; norm_num) k
      rwa [hx₀_sub] at h
    have hs_le : ∀ k, k ≤ 400 → ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) k‖ ≤ (k : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm1
        have hm : m ≤ 400 := Nat.le_of_succ_le hm1
        have hsm : ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) m‖ ≤ (m : ℝ) := ih hm
        have hm_cast : (m : ℝ) ≤ 400 := by exact_mod_cast hm
        have hgm : ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) m‖ = 1 :=
          (ce_iterate_close_and_grad_unit hx₀_norm (hsm.trans hm_cast)).2
        rw [daRegDir_succ]
        calc ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) m +
              d m • daRegGrad ceSubgrad 1000000 x₀ (1 / 2) m‖
            ≤ ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) m‖ +
                ‖d m • daRegGrad ceSubgrad 1000000 x₀ (1 / 2) m‖ := norm_add_le _ _
          _ = ‖daRegDir ceSubgrad 1000000 x₀ (1 / 2) m‖ +
                d m * ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) m‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hd_pos m).le]
          _ ≤ (m : ℝ) + 1 * 1 := by
                rw [hgm]
                linarith [hd_le_one m]
          _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have hk_props :
        ∀ k, k ≤ 400 →
          ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀‖ ≤ 1 / 10 ∧
            ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ = 1 := fun k hk ↦
      ce_iterate_close_and_grad_unit hx₀_norm ((hs_le k hk).trans (by exact_mod_cast hk))
    have ht_le : t ≤ 400 := minRatioStep_le d 400
    have hg0_ne : ceSubgrad x₀ ≠ 0 := by
      have h0 := (hk_props 0 (Nat.zero_le 400)).2
      rw [daRegGrad_def, daRegIterate_zero] at h0
      intro hz
      rw [hz, norm_zero] at h0
      norm_num at h0
    -- Lower bound on `ceObj (daRegAvgIterate ...) - ceObj 0`.
    have havg_ge : 9 / 10 ≤ ceObj (daRegAvgIterate ceSubgrad 1000000 x₀ (1 / 2) t) - ceObj 0 := by
      rw [ceObj_zero, sub_zero, daRegAvgIterate_def]
      split_ifs with hg0
      · exact absurd hg0 hg0_ne
      · set S : ℝ := ∑ k ∈ range (t + 1), d k
        have hS_pos : 0 < S := sum_pos (fun k _ ↦ hd_pos k) nonempty_range_add_one
        set xHat : E2 :=
          S⁻¹ • ∑ k ∈ range (t + 1), d k • daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k
        have hxHat_sub :
            xHat - x₀ =
              S⁻¹ • ∑ k ∈ range (t + 1),
                d k • (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀) := by
          have hx0_avg : S⁻¹ • ∑ k ∈ range (t + 1), d k • x₀ = x₀ := by
            rw [← sum_smul, smul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul]
          calc xHat - x₀
              = S⁻¹ • (∑ k ∈ range (t + 1), d k • daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k) -
                  S⁻¹ • ∑ k ∈ range (t + 1), d k • x₀ := by rw [hx0_avg]
            _ = S⁻¹ • ((∑ k ∈ range (t + 1), d k • daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k) -
                  ∑ k ∈ range (t + 1), d k • x₀) := (smul_sub _ _ _).symm
            _ = S⁻¹ • ∑ k ∈ range (t + 1),
                  d k • (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀) := by
                rw [← sum_sub_distrib]
                congr 1
                exact sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
        have hxHat_diff : ‖xHat - x₀‖ ≤ 1 / 10 := by
          rw [hxHat_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le)]
          have hsum_norm :
              ‖∑ k ∈ range (t + 1),
                  d k • (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀)‖ ≤
                S * (1 / 10) := by
            calc ‖∑ k ∈ range (t + 1),
                    d k • (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀)‖
                ≤ ∑ k ∈ range (t + 1),
                    ‖d k • (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀)‖ := norm_sum_le _ _
              _ = ∑ k ∈ range (t + 1),
                    d k * ‖daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀‖ :=
                    sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hd_pos k).le]
              _ ≤ ∑ k ∈ range (t + 1), d k * (1 / 10) :=
                    sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
                      ((hk_props k ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans ht_le)).1)
                      (hd_pos k).le
              _ = S * (1 / 10) := (sum_mul _ _ _).symm
          calc S⁻¹ * ‖∑ k ∈ range (t + 1),
                  d k • (daRegIterate ceSubgrad 1000000 x₀ (1 / 2) k - x₀)‖
              ≤ S⁻¹ * (S * (1 / 10)) :=
                mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hS_pos.le)
            _ = 1 / 10 := inv_mul_cancel_left₀ hS_pos.ne' (1 / 10)
        have hxHat_norm : 9 / 10 ≤ ‖xHat‖ := by
          have htri := norm_sub_norm_le x₀ xHat
          rw [norm_sub_rev, hx₀_norm] at htri
          linarith
        exact hxHat_norm.trans (le_max_left _ _)
    -- Upper bound on the unregularized intermediate expression.
    have hlog2_le : log2Plus (d 401 / (1 / 2)) ≤ 1 := by
      have hdiv_pos : 0 < d 401 / (1 / 2) := div_pos (hd_pos 401) (by norm_num)
      have hdiv_le : d 401 / (1 / 2) ≤ 2 := by linarith [hd_le_one 401]
      calc log2Plus (d 401 / (1 / 2))
          ≤ log2Plus 2 := log2Plus_mono hdiv_pos hdiv_le
        _ = 1 := log2Plus_two
    have hgrad_sum_le :
        ∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2 ≤ 401 := by
      have heq :
          ∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2 =
            ∑ _k ∈ range (t + 1), (1 : ℝ) := by
        refine sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ 400 := (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans ht_le
        rw [(hk_props k hk_le).2, one_pow]
      rw [heq, sum_const, card_range, nsmul_eq_mul, mul_one]
      have ht1 : t + 1 ≤ 401 := Nat.succ_le_succ ht_le
      exact_mod_cast ht1
    have hsqrt_le :
        Real.sqrt (∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2) ≤ 21 := by
      calc Real.sqrt (∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2)
          ≤ Real.sqrt 401 := Real.sqrt_le_sqrt hgrad_sum_le
        _ ≤ Real.sqrt ((21 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 21 := Real.sqrt_sq (by norm_num)
    have hlhs_le :
        16 * (log2Plus (d 401 / (1 / 2)) / ((400 : ℝ) + 1)) * ‖x₀ - (0 : E2)‖ *
            Real.sqrt (∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2) ≤
          336 / 401 := by
      rw [hx₀_sub, mul_one]
      have hfac_le : log2Plus (d 401 / (1 / 2)) / ((400 : ℝ) + 1) ≤ 1 / 401 := by
        linarith
      have hfac_nn : 0 ≤ 16 * (log2Plus (d 401 / (1 / 2)) / ((400 : ℝ) + 1)) :=
        mul_nonneg (by norm_num) (div_nonneg (log2Plus_pos _).le (by norm_num))
      calc 16 * (log2Plus (d 401 / (1 / 2)) / ((400 : ℝ) + 1)) *
              Real.sqrt (∑ k ∈ range (t + 1), ‖daRegGrad ceSubgrad 1000000 x₀ (1 / 2) k‖ ^ 2)
          ≤ 16 * (1 / 401) * 21 :=
            mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
        _ = 336 / 401 := by norm_num
    linarith

end Counterexample

/-! ### Non-asymptotic convergence without stepsize modification -/

section UnmodifiedNonAsymptotic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Data-dependent non-asymptotic suboptimality bound for unmodified Dual Averaging with
D-Adaptation at `t = minRatioStep (daDistBound g x₀ d₀) n` when `g x₀ ≠ 0`. -/
theorem daAvgIterate_minRatioStep_suboptimality_le_data
    {f : E → ℝ} {g : E → E} {G : ℝ≥0} {x₀ xStar : E} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ ≠ 0) (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    let d := daDistBound g x₀ d₀
    let t := minRatioStep d n
    f (daAvgIterate g x₀ d₀ t) - f xStar ≤
      16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
          Real.sqrt (∑ k ∈ range (t + 1), ‖daGrad g x₀ d₀ k‖ ^ 2) +
        8 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
          (G : ℝ) ^ 2 / ‖g x₀‖ := by
  classical
  intro d t
  set gk := daGrad g x₀ d₀
  set γ := daStepSize g x₀ d₀
  have hd_pos : ∀ k, 0 < d k := daDistBound_pos g x₀ hd₀_pos
  have hsum_d_pos : 0 < ∑ k ∈ range (t + 1), d k :=
    sum_pos (fun k _ ↦ hd_pos k) nonempty_range_add_one
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  have hgk_le : ∀ k, ‖gk k‖ ≤ (G : ℝ) := fun k ↦ by
    rw [show gk k = daGrad g x₀ d₀ k from rfl, daGrad_def]
    exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
  have hjensen :
      f (daAvgIterate g x₀ d₀ t) - f xStar ≤
        (∑ k ∈ range (t + 1), d k)⁻¹ *
          ∑ k ∈ range (t + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar) := by
    rw [daAvgIterate_def]
    split_ifs with hz
    · exact absurd hz hg₀
    · exact f_weightedAvg_sub_le hf (x := daIterate g x₀ d₀) (w := d) (fStar := f xStar) (n := t)
        (fun k _ ↦ (hd_pos k).le) hsum_d_pos
  have hcomb := sum_daDistBound_mul_suboptimality_le (f := f) hmin hg hg₀ hd₀_pos hd₀ t
  have hγ_sum := sum_daStepSize_mul_norm_sq_le (g := g) (x₀ := x₀) (d₀ := d₀) hg₀ hgk_le t
  have hDd_nn : 0 ≤ ‖x₀ - xStar‖ * d (t + 1) :=
    mul_nonneg (norm_nonneg _) (hd_pos (t + 1)).le
  have htot_sum :
      ∑ k ∈ range (t + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar) ≤
        ‖x₀ - xStar‖ * d (t + 1) *
          (4 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖) := by
    have hm := mul_le_mul_of_nonneg_left hγ_sum hDd_nn
    linarith
  have hstep :
      f (daAvgIterate g x₀ d₀ t) - f xStar ≤
        distRatio d t *
          (‖x₀ - xStar‖ *
            (4 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖)) := by
    calc f (daAvgIterate g x₀ d₀ t) - f xStar
        ≤ (∑ k ∈ range (t + 1), d k)⁻¹ *
            ∑ k ∈ range (t + 1), d k * (f (daIterate g x₀ d₀ k) - f xStar) := hjensen
      _ ≤ (∑ k ∈ range (t + 1), d k)⁻¹ *
            (‖x₀ - xStar‖ * d (t + 1) *
              (4 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖)) :=
          mul_le_mul_of_nonneg_left htot_sum (inv_nonneg.mpr hsum_d_pos.le)
      _ = distRatio d t *
            (‖x₀ - xStar‖ *
              (4 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖)) := by
          rw [distRatio_def]
          ring
  have hd0_eq : d 0 = d₀ := daDistBound_zero g x₀ d₀
  have hd0_pos' : 0 < d 0 := hd0_eq ▸ hd₀_pos
  have hd_le_D : d (n + 1) ≤ ‖x₀ - xStar‖ :=
    daDistBound_le_dist hmin hg hg₀ hd₀_pos hd₀ (n + 1)
  have hd_div_pos : 0 < d (n + 1) / d₀ := div_pos (hd_pos (n + 1)) hd₀_pos
  have hlog_le : Real.logb 2 (d (n + 1) / d 0) ≤ Real.logb 2 (‖x₀ - xStar‖ / d₀) := by
    rw [hd0_eq]
    exact Real.logb_le_logb_of_le one_lt_two hd_div_pos
      (div_le_div_of_nonneg_right hd_le_D hd₀_pos.le)
  have hn1 : 2 * Real.logb 2 (d (n + 1) / d 0) ≤ (n : ℝ) + 1 := by linarith
  have hratio :=
    distRatio_minRatioStep_le_four_mul_log2Plus hd0_pos'
      (fun k _ ↦ daDistBound_le_succ g x₀ d₀ k) hn1
  rw [hd0_eq] at hratio
  have hfactor_nn :
      0 ≤ ‖x₀ - xStar‖ *
        (4 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖) := by
    positivity [norm_nonneg (x₀ - xStar), Real.sqrt_nonneg (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2)]
  calc f (daAvgIterate g x₀ d₀ t) - f xStar
      ≤ (4 * log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) *
          (‖x₀ - xStar‖ *
            (4 * Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) + 2 * (G : ℝ) ^ 2 / ‖g x₀‖)) :=
        hstep.trans (mul_le_mul_of_nonneg_right hratio hfactor_nn)
    _ = 16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) +
          8 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            (G : ℝ) ^ 2 / ‖g x₀‖ := by
        ring

/-- **Worst-case non-asymptotic convergence rate for Dual Averaging without stepsize
modification**: when `g x₀ ≠ 0` and `2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ n`, returning
`daAvgIterate` at `t = minRatioStep (daDistBound g x₀ d₀) n` guarantees
`f (xHat_t) - f xStar ≤ 16 * ‖x₀ - xStar‖ * G * log2Plus (‖x₀ - xStar‖ / d₀) / √(n + 1)
  + 8 * ‖x₀ - xStar‖ * G ^ 2 * log2Plus (‖x₀ - xStar‖ / d₀) / ((n + 1) * ‖g x₀‖)`. -/
theorem daAvgIterate_minRatioStep_suboptimality_le
    {f : E → ℝ} {g : E → E} {G : ℝ≥0} {x₀ xStar : E} {d₀ : ℝ} {n : ℕ}
    (hf : ConvexOn ℝ Set.univ f) (hlip : LipschitzWith G f)
    (hmin : IsMinOn f Set.univ xStar)
    (hg : ∀ x, g x ∈ Optimization.hilbertSubdiff f x)
    (hg₀ : g x₀ ≠ 0) (hd₀_pos : 0 < d₀) (hd₀ : d₀ ≤ ‖x₀ - xStar‖)
    (hn : 2 * Real.logb 2 (‖x₀ - xStar‖ / d₀) ≤ (n : ℝ)) :
    let t := minRatioStep (daDistBound g x₀ d₀) n
    f (daAvgIterate g x₀ d₀ t) - f xStar ≤
      16 * ‖x₀ - xStar‖ * (G : ℝ) * log2Plus (‖x₀ - xStar‖ / d₀) /
          Real.sqrt ((n : ℝ) + 1) +
        8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 * log2Plus (‖x₀ - xStar‖ / d₀) /
          (((n : ℝ) + 1) * ‖g x₀‖) := by
  intro t
  set d := daDistBound g x₀ d₀
  set gk := daGrad g x₀ d₀
  have hdata :=
    daAvgIterate_minRatioStep_suboptimality_le_data hf hlip hmin hg hg₀ hd₀_pos hd₀ hn
  have hd_le_D : d (n + 1) ≤ ‖x₀ - xStar‖ :=
    daDistBound_le_dist hmin hg hg₀ hd₀_pos hd₀ (n + 1)
  have hd_div_pos : 0 < d (n + 1) / d₀ :=
    div_pos (daDistBound_pos g x₀ hd₀_pos (n + 1)) hd₀_pos
  have hlog2_le : log2Plus (d (n + 1) / d₀) ≤ log2Plus (‖x₀ - xStar‖ / d₀) :=
    log2Plus_mono hd_div_pos (div_le_div_of_nonneg_right hd_le_D hd₀_pos.le)
  have hgk_sq_le : ∀ k, ‖gk k‖ ^ 2 ≤ (G : ℝ) ^ 2 := fun k ↦ by
    have hk : ‖gk k‖ ≤ (G : ℝ) := by
      rw [show gk k = daGrad g x₀ d₀ k from rfl, daGrad_def]
      exact norm_subgrad_le_of_lipschitzWith hlip (hg _)
    nlinarith [norm_nonneg (gk k)]
  have ht_le_n : (t : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have ht : t ≤ n := minRatioStep_le d n
    exact_mod_cast Nat.succ_le_succ ht
  have hsqrt_le : Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) ≤
      (G : ℝ) * Real.sqrt ((n : ℝ) + 1) := by
    have hsum_le : ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2 ≤ ((G : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      have h1 : ∑ k ∈ range (t + 1), ‖gk k‖ ^ 2 ≤ ∑ _k ∈ range (t + 1), (G : ℝ) ^ 2 :=
        sum_le_sum fun k _ ↦ hgk_sq_le k
      rw [sum_const, card_range, nsmul_eq_mul] at h1
      push_cast at h1
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have h2 : ((t : ℝ) + 1) * (G : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * (G : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right ht_le_n (sq_nonneg _)
      linarith
    calc Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2)
        ≤ Real.sqrt (((G : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = (G : ℝ) * Real.sqrt ((n : ℝ) + 1) := Real.sqrt_sq (by positivity)
  have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hg₀_pos : 0 < ‖g x₀‖ := norm_pos_iff.mpr hg₀
  have hfrac_le :
      log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1) ≤
        log2Plus (‖x₀ - xStar‖ / d₀) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right hlog2_le hn1_pos.le
  have hterm1 :
      16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
          Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) ≤
        16 * ‖x₀ - xStar‖ * (G : ℝ) * log2Plus (‖x₀ - xStar‖ / d₀) /
          Real.sqrt ((n : ℝ) + 1) := by
    have h1 :
        16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ ≤
          16 * (log2Plus (‖x₀ - xStar‖ / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_le (by norm_num))
        (norm_nonneg _)
    have h2 :
        16 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            Real.sqrt (∑ k ∈ range (t + 1), ‖gk k‖ ^ 2) ≤
          16 * (log2Plus (‖x₀ - xStar‖ / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            ((G : ℝ) * Real.sqrt ((n : ℝ) + 1)) :=
      mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (log2Plus_pos _).le hn1_pos.le)) (norm_nonneg _))
    refine h2.trans_eq ?_
    have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
    field_simp [hn1_pos.ne', hsqrt_pos.ne']
    rw [hsq]
    ring
  have hterm2 :
      8 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
          (G : ℝ) ^ 2 / ‖g x₀‖ ≤
        8 * ‖x₀ - xStar‖ * (G : ℝ) ^ 2 * log2Plus (‖x₀ - xStar‖ / d₀) /
          (((n : ℝ) + 1) * ‖g x₀‖) := by
    have h1 :
        8 * (log2Plus (d (n + 1) / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            (G : ℝ) ^ 2 / ‖g x₀‖ ≤
          8 * (log2Plus (‖x₀ - xStar‖ / d₀) / ((n : ℝ) + 1)) * ‖x₀ - xStar‖ *
            (G : ℝ) ^ 2 / ‖g x₀‖ := by
      refine div_le_div_of_nonneg_right ?_ hg₀_pos.le
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfrac_le (by norm_num)) (norm_nonneg _)
    refine h1.trans_eq ?_
    field_simp [hn1_pos.ne', hg₀_pos.ne']
  exact hdata.trans (add_le_add hterm1 hterm2)

end UnmodifiedNonAsymptotic

end Papers.arxiv_2301_07733
