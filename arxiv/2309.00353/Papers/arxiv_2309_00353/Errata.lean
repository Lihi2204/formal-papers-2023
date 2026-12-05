module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00353.PressureThreshold
public import Papers.arxiv_2309_00353.LowerBoundIntervals
public import Papers.arxiv_2309_00353.UpperBound

/-!
# Counterexamples for Boundary Claims in `arXiv:2309.00353v1`

This module records four genuine-carrier counterexamples corresponding to boundary and
divisibility statements in the compiled source `main.tex`
(`arXiv:2309.00353v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-level partition sum at `B = 1` and `f(n) = 1` (`main.tex` L878–879, `§2.2`)**:
   `levelCritSum_gt_one_counterexample` shows that for `d = 1`, `t = 0`, `n = 1`
   (`linearGap 1 0 1 = 1`), `B = 1` (included in Theorem 1.4, `main.tex` L604), and finite
   nonempty `𝒜 = Icc 1 2`, one has `1 < levelCritSum 1 0 (Icc 1 2) 1 s 1` for every `s : ℝ`, so
   `levelCritSum 1 0 (Icc 1 2) 1 (levelCritDim 1 0 (Icc 1 2) 1 1) 1 ≠ 1`. The repaired identity is
   `levelCritSum_finset_eq_one` under `2 ≤ linearGap d t n ∨ 1 < B`.
2. **Exact divisibility `f(n_k) - 1 = r_k f(N)` (`main.tex` L1073, `§4`)**:
   `no_exact_linearGap_multiple_counterexample` shows that for `d = 2` and `t = 0`,
   `linearGap 2 0 n_k - 1 = 2 * n_k - 1` is odd for every `n_k ≥ 1`, whereas
   `r * linearGap 2 0 N = 2 * r * N` is even for every `N` and `r`. The repaired Cantor schedule
   uses the Euclidean quotient `rBlock` with `< f(N)` deterministic `2`-digit padding (`§6` L1843).
3. **Sibling fundamental-interval gap factor `1 / M` (`main.tex` L1170–1172, `§4.1`)**:
   `sibling_gap_one_div_M_counterexample` exhibits admissible prefixes `a = (1, 1)` and `b = (1, 2)`
   at order `2` inside the initial `𝒰`-block for `d = 1`, `t = 0`, `M ≥ 2` (in particular all
   `M > 2`), `N ≥ 3`, `B ≥ 1`, `0 < s < 1`, and any valid schedule `n` with
   `1 ≤ rBlock 1 0 N n 1` (together with an explicit schedule witness satisfying
   `2 ≤ rBlock 1 0 N n 1`), where `x = 2 / 3 ∈ J_2(1, 1)` and
   `y = (2 * M + 3) / (3 * M + 4) ∈ J_2(1, 2)` satisfy
   `dist x y = 1 / (9 * M + 12) < 1 / (6 * M + 9) = (1 / M) * diam(J_2(1, 1))`. The repaired lower
   bound is `dist_fundInterval_ge_of_ne` with factor `1 / (6 * M)`.
4. **Bounded-product reciprocal power sum near `φ(n) = 1` (`main.tex` L1730–1735 Lemma 5.1, `§5`)**:
   `bounded_prod_rpow_sum_counterexample` shows that for `φ(n) = 1 + 1 / (n + 2) > 1` and `k = 2`,
   the tuple `(1, 1)` contributes `1` to the sum over `Nat.strictBoundedProdTuples (φ n) 2` for
   every `n`, whereas `φ(n)^{1 - s} * log(φ(n)) → 0` as `n → ∞`, so no constant `C` bounds the sum
   by `C * φ(n)^{1 - s} * (log φ(n))^{2 - 1}`. The repaired bound is
   `Nat.sum_inv_strictBoundedProdTuples_le` (with `(1 + log x)^{k - 1}` for `x ≥ 1`, or
   `sum_inv_rpow_strictBoundedProd_le` for `φ(n) ≥ exp 1`).
-/

public section

namespace Papers.arxiv_2309_00353

open Filter Function GenContFract Set
open scoped ENNReal Topology

/-! ### 1. Finite-Level Partition Sum at `B = 1` and `f(n) = 1` (`main.tex` L878–879) -/

/-- Counterexample to the finite-alphabet normalization claim `levelCritSum = 1` at
`s = s_B(𝒜, n)` (`main.tex` L878–879, `§2.2`) when `d = 1`, `t = 0`, `n = 1`
(`linearGap 1 0 1 = 1`), `B = 1`, and `𝒜 = Icc 1 2`: the single-digit words `(1)` and `(2)` have
continuant denominators `q_1(1) = 1` and `q_1(2) = 2`, so `levelCritSum 1 0 (Icc 1 2) 1 s 1 ≥
1 + 2^{-2s} > 1` for every `s : ℝ` independently of any `sInf` convention, and in particular
`levelCritSum 1 0 (Icc 1 2) 1 (levelCritDim 1 0 (Icc 1 2) 1 1) 1 ≠ 1`. -/
theorem levelCritSum_gt_one_counterexample :
    (∀ s : ℝ, 1 < levelCritSum 1 0 (Icc 1 2) 1 s 1) ∧
      levelCritSum 1 0 (Icc 1 2) 1 (levelCritDim 1 0 (Icc 1 2) 1 1) 1 ≠ 1 := by
  have hall : ∀ s : ℝ, 1 < levelCritSum 1 0 (Icc 1 2) 1 s 1 := fun s ↦ by
    rw [levelCritSum_def, show linearGap 1 0 1 = 1 by simp [linearGap_apply]]
    let w₁ : Fin 1 → Icc (1 : ℕ) 2 := fun _ ↦ ⟨1, mem_Icc.mpr ⟨le_rfl, by decide⟩⟩
    let w₂ : Fin 1 → Icc (1 : ℕ) 2 := fun _ ↦ ⟨2, mem_Icc.mpr ⟨by decide, le_rfl⟩⟩
    have hw_ne : w₁ ≠ w₂ := fun h ↦ by
      have := congrArg Subtype.val (congrFun h 0)
      norm_num [w₁, w₂] at this
    let term : (Fin 1 → Icc (1 : ℕ) 2) → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal
        ((cfDenSeq (wordSeq fun i ↦ (w i).1) 1 : ℝ) ^ (-2 * s) *
          (1 : ℝ) ^ (-(2 * s - 1) * ((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))
    have hq1 : cfDenSeq (wordSeq fun i ↦ (w₁ i).1) 1 = 1 := by
      rw [cfDenSeq_one, wordSeq_apply (i := ⟨0, Nat.zero_lt_one⟩)]
    have hq2 : cfDenSeq (wordSeq fun i ↦ (w₂ i).1) 1 = 2 := by
      rw [cfDenSeq_one, wordSeq_apply (i := ⟨0, Nat.zero_lt_one⟩)]
    have ht1 : term w₁ = ENNReal.ofReal 1 := by
      simp only [term, hq1, Nat.cast_one, Real.one_rpow, mul_one]
    have ht2 : term w₂ = ENNReal.ofReal ((2 : ℝ) ^ (-2 * s)) := by
      simp only [term, hq2, Nat.cast_ofNat, Real.one_rpow, mul_one]
    have hpos : 0 < (2 : ℝ) ^ (-2 * s) := Real.rpow_pos_of_pos two_pos _
    have hpair : ENNReal.ofReal (1 + (2 : ℝ) ^ (-2 * s)) ≤ ∑' w, term w := by
      rw [ENNReal.ofReal_add zero_le_one hpos.le, ← ht1, ← ht2, ← Finset.sum_pair hw_ne]
      exact sum_le_tsum ({w₁, w₂} : Finset _)
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ < ENNReal.ofReal (1 + (2 : ℝ) ^ (-2 * s)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      _ ≤ ∑' w, term w := hpair
  exact ⟨hall, (hall _).ne'⟩

/-! ### 2. Parity Obstruction to `f(n_k) - 1 = r_k f(N)` (`main.tex` L1073) -/

/-- Counterexample to the exact block-divisibility step `f(n_k) - 1 = r_k f(N)` (`main.tex` L1073,
`§4`): for standing parameters `d = 2` (`1 ≤ d`) and `t = 0`, `linearGap 2 0 n_k = 2 * n_k ≥ 2` for
every `n_k ≥ 1`, so `linearGap 2 0 n_k - 1` is odd whereas `r * linearGap 2 0 N = 2 * r * N` is
even in both `ℕ` and `ℤ` for all `N, r : ℕ` (in particular all `N > 2` and `r ≥ 1`). -/
theorem no_exact_linearGap_multiple_counterexample (N r n_k : ℕ) (hn : 1 ≤ n_k) :
    linearGap 2 0 n_k - 1 ≠ r * linearGap 2 0 N ∧
      ((linearGap 2 0 n_k : ℤ) - 1 ≠ (r : ℤ) * (linearGap 2 0 N : ℤ)) := by
  simp only [linearGap_apply, add_zero, Nat.cast_mul, Nat.cast_ofNat]
  rw [show r * (2 * N) = 2 * (r * N) by ring,
    show (r : ℤ) * (2 * (N : ℤ)) = 2 * ((r : ℤ) * (N : ℤ)) by ring]
  exact ⟨by omega, by omega⟩

/-! ### 3. Sibling Fundamental-Interval Gap Factor `1 / M` (`main.tex` L1170–1172) -/

/-- Explicit schedule witness `n_0 = 0`, `n_1 = 2 * N + 1`, `n_{k+2} = n_{k+1}^2 + 2` for the
lower-bound Cantor construction at `d = 1`, `t = 0`. -/
private def errataSchedule (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2 * N + 1
  | k + 2 => errataSchedule N (k + 1) * errataSchedule N (k + 1) + 2

private lemma isValidSchedule_errataSchedule (N : ℕ) :
    IsValidSchedule 1 0 (errataSchedule N) := by
  rw [isValidSchedule_iff]
  refine ⟨rfl, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨?_, ?_⟩
  · cases m with
    | zero => simp [errataSchedule]
    | succ _ => simp [errataSchedule]
  · simp only [linearGap_apply, one_mul, add_zero]
    change errataSchedule N (m + 1) * errataSchedule N (m + 1) <
      (errataSchedule N (m + 1) * errataSchedule N (m + 1) + 2) - 1
    omega

private lemma two_le_rBlock_errataSchedule {N : ℕ} (hN : 1 ≤ N) :
    2 ≤ rBlock 1 0 N (errataSchedule N) 1 := by
  rw [rBlock_def, errataSchedule, linearGap_apply, linearGap_apply]
  simp only [one_mul, add_zero, Nat.add_sub_cancel]
  rw [Nat.mul_div_cancel 2 hN]

private lemma stepSpec_zero_eq_uBlock {N : ℕ} {n : ℕ → ℕ} (hn : IsValidSchedule 1 0 n)
    (hr : 1 ≤ rBlock 1 0 N n 1) :
    stepSpec 1 0 N n 0 = .uBlock 0 := by
  have hst0 : cumSteps 1 0 N n 1 ≤ 0 := by simp
  have hst1 : 0 < cumSteps 1 0 N n 2 := by
    rw [cumSteps_succ, cumSteps_one, zero_add, stageSteps_def, ite_eq_right one_ne_zero]
    have := hn.one_le le_rfl
    omega
  have hstage : stageOfStep 1 0 N n 0 = 1 :=
    (stageOfStep_eq_iff hn le_rfl).mpr ⟨hst0, hst1⟩
  rw [stepSpec_def, hstage]
  simp only [cumSteps_one, Nat.sub_zero, firstUCount_def, ↓reduceIte]
  rw [ite_eq_left (by omega : 0 < rBlock 1 0 N n 1), zero_mul]

private lemma classifyIndex_one_two_three_uBlock {N : ℕ} (hN : 3 ≤ N) {n : ℕ → ℕ}
    (hn : IsValidSchedule 1 0 n) (hr : 1 ≤ rBlock 1 0 N n 1) :
    classifyIndex 1 0 N n 1 = .uBlock 0 0 ∧
      classifyIndex 1 0 N n 2 = .uBlock 0 1 ∧
      classifyIndex 1 0 N n 3 = .uBlock 0 2 := by
  have hp := stepSpec_zero_eq_uBlock hn hr
  have hN1 : 1 ≤ N := by omega
  have hfN : linearGap 1 0 N = N := by simp [linearGap_apply]
  refine ⟨?_, ?_, ?_⟩
  · simpa using classifyIndex_uBlock_of_stepSpec le_rfl hN1 hn hp ⟨0, by omega⟩
  · simpa using classifyIndex_uBlock_of_stepSpec le_rfl hN1 hn hp ⟨1, by omega⟩
  · simpa using classifyIndex_uBlock_of_stepSpec le_rfl hN1 hn hp ⟨2, by omega⟩

private lemma continuants_one_one :
    let a : ℕ → ℕ := fun _ ↦ 1
    cfDenSeq a 1 = 1 ∧ cfDenSeq a 2 = 2 ∧
      cfNumSeqInt 0 a 1 = 1 ∧ cfNumSeqInt 0 a 2 = 1 := by
  dsimp only
  have hq1 : cfDenSeq (fun _ ↦ 1) 1 = 1 := by
    rw [cfDenSeq_succ_eq_mul_add_prev _ 0, cfDenSeq_zero, cfDenPrev_zero]
  have hq2 : cfDenSeq (fun _ ↦ 1) 2 = 2 := by
    rw [cfDenSeq_succ_eq_mul_add_prev _ 1, hq1, cfDenPrev_succ, cfDenSeq_zero]
  have hp1 : cfNumSeqInt 0 (fun _ ↦ 1) 1 = 1 := by
    rw [cfNumSeqInt_zero_succ_eq_mul_add_prev _ 0, cfNumSeqInt_zero, cfNumZeroPrev_zero]
    rfl
  have hp2 : cfNumSeqInt 0 (fun _ ↦ 1) 2 = 1 := by
    rw [cfNumSeqInt_zero_succ_eq_mul_add_prev _ 1, hp1, cfNumZeroPrev_succ, cfNumSeqInt_zero]
    rfl
  exact ⟨hq1, hq2, hp1, hp2⟩

private lemma continuants_one_two :
    let b : ℕ → ℕ := Function.update (fun _ ↦ 1) 2 2
    cfDenSeq b 1 = 1 ∧ cfDenSeq b 2 = 3 ∧
      cfNumSeqInt 0 b 1 = 1 ∧ cfNumSeqInt 0 b 2 = 2 := by
  dsimp only
  let b : ℕ → ℕ := Function.update (fun _ ↦ 1) 2 2
  have hb1 : b 1 = 1 := by simp [b]
  have hb2 : b 2 = 2 := by simp [b]
  have hq1 : cfDenSeq b 1 = 1 := by
    rw [cfDenSeq_succ_eq_mul_add_prev b 0, hb1, cfDenSeq_zero, cfDenPrev_zero]
  have hq2 : cfDenSeq b 2 = 3 := by
    rw [cfDenSeq_succ_eq_mul_add_prev b 1, hb2, hq1, cfDenPrev_succ, cfDenSeq_zero]
  have hp1 : cfNumSeqInt 0 b 1 = 1 := by
    rw [cfNumSeqInt_zero_succ_eq_mul_add_prev b 0, hb1, cfNumSeqInt_zero, cfNumZeroPrev_zero]
    rfl
  have hp2 : cfNumSeqInt 0 b 2 = 2 := by
    rw [cfNumSeqInt_zero_succ_eq_mul_add_prev b 1, hb2, hp1, cfNumZeroPrev_succ, cfNumSeqInt_zero]
    rfl
  exact ⟨hq1, hq2, hp1, hp2⟩

/-- Counterexample to the sibling gap inequality `g_n(a_1, …, a_n) ≥ (1 / M) |J_n(a_1, …, a_n)|`
(`main.tex` L1170–1172 `\eqref{gap}`, `§4.1`) under the local assumptions of `§4` (`d = 1`,
`t = 0`, any `M ≥ 2` and in particular all `M > 2`, any `N ≥ 3`, any `B ≥ 1` such as `B = 2 > 1`,
any `0 < s < 1` including `0 < s < s_B(M, N)`, and any valid schedule `n` with
`1 ≤ rBlock 1 0 N n 1`, together with an explicit valid schedule witness having
`2 ≤ rBlock 1 0 N n 1`): at order `len = 2`, the distinct admissible prefixes `a = (1, 1)` and
`b = (1, 2)` have `x = 2 / 3 ∈ J_2(1, 1)` and `y = (2 * M + 3) / (3 * M + 4) ∈ J_2(1, 2)` with
`dist x y = 1 / (9 * M + 12) < 1 / (6 * M + 9) = (1 / M) * diam(J_2(1, 1))`. -/
theorem sibling_gap_one_div_M_counterexample {M N : ℕ} (hM : 2 ≤ M) (hN : 3 ≤ N) :
    (∃ n : ℕ → ℕ, IsValidSchedule 1 0 n ∧ 2 ≤ rBlock 1 0 N n 1) ∧
      (∃ s : ℝ, 0 < s ∧ s < 1 ∧ s < levelCritDim 1 0 (Icc 1 M) 2 N) ∧
      ∀ {B s : ℝ}, 1 ≤ B → 0 < s → s < 1 →
        ∀ {n : ℕ → ℕ}, IsValidSchedule 1 0 n → 1 ≤ rBlock 1 0 N n 1 →
          let a : ℕ → ℕ := fun _ ↦ 1
          let b : ℕ → ℕ := Function.update (fun _ ↦ 1) 2 2
          let x : ℝ := 2 / 3
          let y : ℝ := (2 * (M : ℝ) + 3) / (3 * (M : ℝ) + 4)
          admissiblePrefix 1 0 B s M N n 2 a ∧
            admissiblePrefix 1 0 B s M N n 2 b ∧
            (∃ j, 1 ≤ j ∧ j ≤ 2 ∧ a j ≠ b j) ∧
            x ∈ fundInterval 1 0 B s M N n 2 a ∧
            y ∈ fundInterval 1 0 B s M N n 2 b ∧
            dist x y < (1 / (M : ℝ)) * Metric.diam (fundInterval 1 0 B s M N n 2 a) := by
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hs_pos : 0 < levelCritDim 1 0 (Icc 1 M) 2 N :=
    levelCritDim_Icc_pos le_rfl 0 hM (by norm_num) hN1 (Or.inr one_lt_two)
  refine ⟨⟨errataSchedule N, isValidSchedule_errataSchedule N, two_le_rBlock_errataSchedule hN1⟩,
    ⟨min (levelCritDim 1 0 (Icc 1 M) 2 N) 1 / 2,
      half_pos (lt_min hs_pos zero_lt_one),
      (div_lt_iff₀ two_pos).mpr (by linarith [min_le_right (levelCritDim 1 0 (Icc 1 M) 2 N) 1]),
      (div_lt_iff₀ two_pos).mpr (by linarith [min_le_left (levelCritDim 1 0 (Icc 1 M) 2 N) 1])⟩,
    fun {B s} hB hs0 hs1 {n} hn hr ↦ ?_⟩
  dsimp only
  let a : ℕ → ℕ := fun _ ↦ 1
  let b : ℕ → ℕ := Function.update (fun _ ↦ 1) 2 2
  obtain ⟨hc1, hc2, hc3⟩ := classifyIndex_one_two_three_uBlock hN hn hr
  have hadm_a : admissiblePrefix 1 0 B s M N n 2 a := by
    rw [admissiblePrefix_iff]
    intro idx h1 h2
    have hidx : idx = 1 ∨ idx = 2 := by omega
    rcases hidx with rfl | rfl
    · rw [stepConstraint_def, hc1]; exact ⟨le_rfl, hM1⟩
    · rw [stepConstraint_def, hc2]; exact ⟨le_rfl, hM1⟩
  have hadm_b : admissiblePrefix 1 0 B s M N n 2 b := by
    rw [admissiblePrefix_iff]
    intro idx h1 h2
    have hidx : idx = 1 ∨ idx = 2 := by omega
    rcases hidx with rfl | rfl
    · rw [stepConstraint_def, hc1]; simp [b, hM1]
    · rw [stepConstraint_def, hc2]; simp [b, hM]
  have hne : ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ a j ≠ b j := ⟨2, by decide, le_rfl, by simp [a, b]⟩
  have ha_pos := admissiblePrefix_one_le le_rfl hB hs0 hs1 hn hadm_a
  have hb_pos := admissiblePrefix_one_le le_rfl hB hs0 hs1 hn hadm_b
  have hlo3 : stepLo 1 0 B s N n 3 = 1 := by rw [stepLo_def, hc3]
  have hhi3 : stepHi 1 0 B s M N n 3 = M := by rw [stepHi_def, hc3]
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hu_le_one : 1 / ((M : ℝ) + 1) ≤ (1 : ℝ) :=
    (div_le_one hM1_pos).mpr (by linarith)
  obtain ⟨hqa1, hqa2, hpa1, hpa2⟩ := continuants_one_one
  obtain ⟨hqb1, hqb2, hpb1, hpb2⟩ := continuants_one_two
  have hx_mem : (2 / 3 : ℝ) ∈ fundInterval 1 0 B s M N n 2 a := by
    rw [fundInterval_eq_image_Icc le_rfl hB hs0 hs1 hM1 hn (by decide) ha_pos, hlo3, hhi3]
    refine ⟨1, ⟨by simpa using hu_le_one, by norm_num⟩, ?_⟩
    rw [cylinderParamEval_def, cfNumZeroPrev_succ, cfDenPrev_succ, hpa2, hpa1, hqa2, hqa1]
    norm_num
  have hy_mem : ((2 * (M : ℝ) + 3) / (3 * (M : ℝ) + 4)) ∈ fundInterval 1 0 B s M N n 2 b := by
    rw [fundInterval_eq_image_Icc le_rfl hB hs0 hs1 hM1 hn (by decide) hb_pos, hlo3, hhi3]
    refine ⟨1 / ((M : ℝ) + 1), ⟨le_rfl, by simpa using hu_le_one⟩, ?_⟩
    rw [cylinderParamEval_def, cfNumZeroPrev_succ, cfDenPrev_succ, hpb2, hpb1, hqb2, hqb1]
    field_simp [hM1_pos.ne', (by positivity : (3 : ℝ) * (M : ℝ) + 4 ≠ 0),
      (by positivity : (3 : ℝ) + 1 / ((M : ℝ) + 1) * 1 ≠ 0)]
    ring
  have hdiam : Metric.diam (fundInterval 1 0 B s M N n 2 a) = (M : ℝ) / (6 * (M : ℝ) + 9) := by
    rw [diam_fundInterval_eq le_rfl hB hs0 hs1 hM1 hn (by decide) ha_pos, hlo3, hhi3]
    change ((M + 1 - 1 : ℕ) : ℝ) /
        ((((M : ℝ) + 1) * (cfDenSeq a 2 : ℝ) + (cfDenSeq a 1 : ℝ)) *
          ((1 : ℕ) * (cfDenSeq a 2 : ℝ) + (cfDenSeq a 1 : ℝ))) =
      (M : ℝ) / (6 * (M : ℝ) + 9)
    rw [Nat.add_sub_cancel, hqa2, hqa1]
    push_cast
    ring
  have hdist : dist ((2 : ℝ) / 3) ((2 * (M : ℝ) + 3) / (3 * (M : ℝ) + 4)) =
      1 / (9 * (M : ℝ) + 12) := by
    have hdiff : (2 : ℝ) / 3 - (2 * (M : ℝ) + 3) / (3 * (M : ℝ) + 4) =
        -(1 / (9 * (M : ℝ) + 12)) := by
      field_simp [(by positivity : (3 : ℝ) * (M : ℝ) + 4 ≠ 0),
        (by positivity : (9 : ℝ) * (M : ℝ) + 12 ≠ 0)]
      ring
    rw [Real.dist_eq, hdiff, abs_neg, abs_of_pos (by positivity)]
  have hgap_lt : dist ((2 : ℝ) / 3) ((2 * (M : ℝ) + 3) / (3 * (M : ℝ) + 4)) <
      (1 / (M : ℝ)) * Metric.diam (fundInterval 1 0 B s M N n 2 a) := by
    rw [hdist, hdiam,
      show (1 / (M : ℝ)) * ((M : ℝ) / (6 * (M : ℝ) + 9)) = 1 / (6 * (M : ℝ) + 9) by
        field_simp [hMr_pos.ne', (by positivity : (6 : ℝ) * (M : ℝ) + 9 ≠ 0)]]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact ⟨hadm_a, hadm_b, hne, hx_mem, hy_mem, hgap_lt⟩

/-! ### 4. Bounded-Product Reciprocal Power Sum Near `1` (`main.tex` L1730–1735) -/

/-- Counterexample to Lemma 5.1 (`main.tex` L1730–1735 `\label{lem31}`, `§5`) for arbitrary
positive functions `φ : ℕ → ℝ`: at `k = 2` and any exponent `s : ℝ` (in particular all
`s ∈ (1 / 2, 1)`), the strictly above-unit positive sequence `φ(n) = 1 + 1 / (n + 2)` satisfies
`0 < φ n`, `1 < φ n`, and `0 < Real.log (φ n)` for every `n : ℕ`, while the all-ones tuple
`(1, 1) ∈ Nat.strictBoundedProdTuples (φ n) 2` forces the reciprocal power sum to be at least `1`
even as `φ(n)^{1 - s} * (Real.log (φ n))^{2 - 1} → 0`. -/
theorem bounded_prod_rpow_sum_counterexample (s : ℝ) :
    let φ : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
    (∀ n : ℕ, 0 < φ n ∧ 1 < φ n ∧ 0 < Real.log (φ n)) ∧
      ∀ C : ℝ, ∃ n : ℕ, 1 ≤ n ∧
        C * φ n ^ (1 - s) * (Real.log (φ n)) ^ (2 - 1) <
          ∑ a ∈ Nat.strictBoundedProdTuples (φ n) 2, (∏ i : Fin 2, (a i : ℝ)) ^ (-s) := by
  dsimp only
  let φ : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
  have hφ_gt : ∀ n : ℕ, 1 < φ n := fun n ↦ by
    dsimp [φ]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have hφ_props : ∀ n : ℕ, 0 < φ n ∧ 1 < φ n ∧ 0 < Real.log (φ n) := fun n ↦
    ⟨zero_lt_one.trans (hφ_gt n), hφ_gt n, Real.log_pos (hφ_gt n)⟩
  have hsum_ge_one : ∀ n : ℕ,
      1 ≤ ∑ a ∈ Nat.strictBoundedProdTuples (φ n) 2, (∏ i : Fin 2, (a i : ℝ)) ^ (-s) := fun n ↦ by
    let u : Fin 2 → ℕ := fun _ ↦ 1
    have hu_mem : u ∈ Nat.strictBoundedProdTuples (φ n) 2 := by
      rw [Nat.mem_strictBoundedProdTuples_iff]
      exact ⟨fun _ ↦ le_rfl, by simpa [u] using hφ_gt n⟩
    have hle := Finset.single_le_sum
      (f := fun a : Fin 2 → ℕ ↦ (∏ i : Fin 2, (a i : ℝ)) ^ (-s))
      (fun a _ ↦ Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _) hu_mem
    simpa [u] using hle
  have htend_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) (by linarith)
  have htend_φ : Tendsto φ atTop (𝓝 1) := by
    simpa [φ] using tendsto_const_nhds.add htend_inv
  have htend_rpow : Tendsto (fun n : ℕ ↦ φ n ^ (1 - s)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_rpow_const 1 (1 - s) (Or.inl one_ne_zero)).tendsto.comp htend_φ
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp htend_φ
  refine ⟨hφ_props, fun C ↦ ?_⟩
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ C * φ n ^ (1 - s) * (Real.log (φ n)) ^ (2 - 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).mul htend_rpow).mul htend_log
  obtain ⟨n, hn1, hlt⟩ :=
    ((eventually_ge_atTop 1).and (htend_rhs.eventually (eventually_lt_nhds zero_lt_one))).exists
  exact ⟨n, hn1, hlt.trans_le (hsum_ge_one n)⟩

end Papers.arxiv_2309_00353
