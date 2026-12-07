module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v3), https://arxiv.org/abs/2306.00196v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.ContinuousVirtualChain

/-!
# Continuous-Time Disagreement-Period Decomposition and Survival Domination

This module formalizes the uniformized exponential-timer disagreement-period decomposition of the
embedded `FTVA-CT` Markov chain (`ftvaCTJointMatrix`) from Appendix F.2–F.4
(`CT-proof-neurips23f.tex`) of `arXiv:2306.00196v3`:

1. **Disagreement-event / continuation-step decomposition (`ctDisArmStep`, `ctContArmStep`,
   `ctDisMatrix`, `ctContMatrix`)**: splits `ftvaCTJointMatrix G π (ctTimerRate G) sel` for each
   arm `i` into nonnegative disagreement-event transitions `ctDisMatrix` and continuation
   transitions `ctContMatrix`, recovering the exact instantaneous disagreement rate `d(s, ŝ)`.
2. **Survival function & Leader-Follower domination (Lemma 10)**: defines `ctArmDisagreeSurv`
and `ctLFSyncSurv`,
   proves `ctArmDisagreeSurv ≤ ctLFSyncSurv` via coordinate projection onto
   `ctLeaderFollowerMatrix`, proves `hasSum_ctLFSyncSurv`, and bounds
   `∑' k, ctArmDisagreeSurv G π sel i k y ≤ (2 * N * ctTimerRate G) * ctMaxMeanSyncTime hG hπ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Uniformized Disagreement-Event and Continuation Decomposition -/

section CTDisagreementDecomposition
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Per-arm uniformization rate `γ = 2 * maxExitRate G + 1` ensuring
`2 * γ = 4 * maxExitRate G + 2 ≥ 3 * maxExitRate G`. -/
@[expose]
noncomputable def ctTimerRate (G : S → Fin 2 → S → ℝ) : ℝ := 2 * maxExitRate G + 1

lemma ctTimerRate_def (G : S → Fin 2 → S → ℝ) : ctTimerRate G = 2 * maxExitRate G + 1 := rfl

/-- `ctTimerRate G` is strictly positive. -/
theorem ctTimerRate_pos (G : S → Fin 2 → S → ℝ) : 0 < ctTimerRate G := by
  linarith [ctTimerRate_def G, maxExitRate_nonneg G]

/-- `ctTimerRate G` is nonzero. -/
theorem ctTimerRate_ne_zero (G : S → Fin 2 → S → ℝ) : ctTimerRate G ≠ 0 := (ctTimerRate_pos G).ne'

/-- `maxExitRate G ≤ ctTimerRate G`. -/
theorem maxExitRate_le_ctTimerRate (G : S → Fin 2 → S → ℝ) : maxExitRate G ≤ ctTimerRate G := by
  linarith [ctTimerRate_def G, maxExitRate_nonneg G]

/-- `3 * maxExitRate G ≤ 2 * ctTimerRate G`. -/
theorem three_mul_maxExitRate_le_two_mul_ctTimerRate (G : S → Fin 2 → S → ℝ) :
    3 * maxExitRate G ≤ 2 * ctTimerRate G := by
  linarith [ctTimerRate_def G, maxExitRate_nonneg G]

/-- For `N > 0`, `2 * maxExitRate G ≤ 2 * N * ctTimerRate G`. -/
theorem two_mul_maxExitRate_le_two_mul_nat_mul_ctTimerRate {N : ℕ} (hN : 0 < N)
    (G : S → Fin 2 → S → ℝ) : 2 * maxExitRate G ≤ 2 * (N : ℝ) * ctTimerRate G := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hγ_le := maxExitRate_le_ctTimerRate G
  have hγ_nn := (ctTimerRate_pos G).le
  nlinarith

/-- Single-arm disagreement-event sub-kernel at uniformization rate `r`:
when `a = aHat`, zero; when `a ≠ aHat ∧ s = sHat`, captures uncoupled real jumps (`G s a s' / r`)
and virtual jumps (`G sHat aHat sHat' / r`); when `a ≠ aHat ∧ s ≠ sHat`, captures real jumps
(`G s a s' / r`) and exponential timer ticks (`ctExitRate G s aHat / r`) on the diagonal. -/
@[expose]
noncomputable def ctDisArmStep (G : S → Fin 2 → S → ℝ) (r : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) : ℝ :=
  if a = aHat then 0
  else if s = sHat then
    if s' ≠ s ∧ sHat' = sHat then G s a s' / r
    else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' / r
    else 0
  else
    if s' ≠ s ∧ sHat' = sHat then G s a s' / r
    else if s' = s ∧ sHat' = sHat then ctExitRate G s aHat / r
    else 0

@[simp, grind =]
lemma ctDisArmStep_apply (G : S → Fin 2 → S → ℝ) (r : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    ctDisArmStep G r s a sHat aHat s' sHat' =
      if a = aHat then 0
      else if s = sHat then
        if s' ≠ s ∧ sHat' = sHat then G s a s' / r
        else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' / r
        else 0
      else
        if s' ≠ s ∧ sHat' = sHat then G s a s' / r
        else if s' = s ∧ sHat' = sHat then ctExitRate G s aHat / r
        else 0 := rfl

/-- Single-arm continuation sub-kernel `ctCoupledArmStep - ctDisArmStep`. -/
@[expose]
noncomputable def ctContArmStep (G : S → Fin 2 → S → ℝ) (r : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) : ℝ :=
  ctCoupledArmStep G r s a sHat aHat s' sHat' - ctDisArmStep G r s a sHat aHat s' sHat'

@[simp, grind =]
lemma ctContArmStep_apply (G : S → Fin 2 → S → ℝ) (r : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    ctContArmStep G r s a sHat aHat s' sHat' =
      ctCoupledArmStep G r s a sHat aHat s' sHat' -
        ctDisArmStep G r s a sHat aHat s' sHat' := rfl

/-- `ctDisArmStep G r` is entrywise nonnegative for `0 < r`. -/
theorem ctDisArmStep_nonneg {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {r : ℝ} (hr_pos : 0 < r) (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    0 ≤ ctDisArmStep G r s a sHat aHat s' sHat' := by
  rw [ctDisArmStep_apply]; split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact div_nonneg (hG.nonneg_of_ne s a h3.1) hr_pos.le
  · exact div_nonneg (hG.nonneg_of_ne sHat aHat h4.2) hr_pos.le
  · exact le_rfl
  · exact div_nonneg (hG.nonneg_of_ne s a h5.1) hr_pos.le
  · exact div_nonneg (hG.ctExitRate_nonneg s aHat) hr_pos.le
  · exact le_rfl

/-- `ctContArmStep G r` is entrywise nonnegative whenever `0 < r` and `3 * maxExitRate G ≤ r`. -/
theorem ctContArmStep_nonneg {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {r : ℝ} (hr_pos : 0 < r) (hr : 3 * maxExitRate G ≤ r)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    0 ≤ ctContArmStep G r s a sHat aHat s' sHat' := by
  have h2r : 2 * maxExitRate G ≤ r := by linarith [maxExitRate_nonneg G]
  rw [ctContArmStep_apply]
  by_cases ha : a = aHat
  · simp only [ctDisArmStep_apply, ha, ↓reduceIte, sub_zero]
    exact ctCoupledArmStep_nonneg hG hr_pos h2r s aHat sHat aHat s' sHat'
  · rw [ctCoupledArmStep_apply, ctDisArmStep_apply]
    simp only [ha, and_false, ↓reduceIte]
    by_cases hs : s = sHat
    · subst hs
      simp only [↓reduceIte]
      by_cases h1 : s' = s <;> by_cases h2 : sHat' = s
      · simp only [h1, h2, and_self, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
          sub_zero]
        have hsum_le : ctExitRate G s a + ctExitRate G s aHat ≤ r := by
          linarith [ctExitRate_le_maxExitRate G s a, ctExitRate_le_maxExitRate G s aHat]
        linarith [(div_le_one hr_pos).mpr hsum_le]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · simp only [hs, ↓reduceIte]
      by_cases h1 : s' = s <;> by_cases h2 : sHat' = sHat
      · simp only [h1, h2, and_self, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        have hsum_le :
            ctExitRate G s a + ctExitRate G sHat aHat + ctExitRate G s aHat ≤ r := by
          linarith [ctExitRate_le_maxExitRate G s a, ctExitRate_le_maxExitRate G sHat aHat,
            ctExitRate_le_maxExitRate G s aHat]
        have hdiv_le :
            (ctExitRate G s a + ctExitRate G sHat aHat + ctExitRate G s aHat) / r ≤ 1 :=
          (div_le_one hr_pos).mpr hsum_le
        rw [add_div] at hdiv_le
        linarith
      · simp only [h1, h2, and_false, ne_eq, not_true_eq_false, not_false_eq_true,
          and_self, ↓reduceIte, sub_zero]
        exact div_nonneg (hG.nonneg_of_ne sHat aHat h2) hr_pos.le
      · simp [h1, h2]
      · simp [h1, h2]

/-- A synchronized arm (`s = sHat`) never becomes state-disagreeing (`s' ≠ sHat'`) under
`ctContArmStep`. -/
theorem ctContArmStep_eq_zero_of_eq_of_ne (G : S → Fin 2 → S → ℝ) (r : ℝ)
    {s sHat s' sHat' : S} (a aHat : Fin 2) (hs : s = sHat) (hs' : s' ≠ sHat') :
    ctContArmStep G r s a sHat aHat s' sHat' = 0 := by
  subst hs
  rw [ctContArmStep_apply, ctCoupledArmStep_apply, ctDisArmStep_apply]
  by_cases ha : a = aHat
  · simp [ha, hs']
  · have hnot : ¬(s' = s ∧ sHat' = s) := fun h ↦ hs' (h.1.trans h.2.symm)
    simp only [ha, and_false, ↓reduceIte, hnot]
    by_cases h1 : s' = s <;> by_cases h2 : sHat' = s <;> simp [h1, h2]

/-- Pointwise leader-follower domination of `ctContArmStep` when `s ≠ sHat`: replacing real action
`a` by `aHat` only increases every entry of `ctContArmStep` up to `ctCoupledArmStep`. -/
theorem ctContArmStep_le_ctCoupledArmStep_of_ne {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {r : ℝ} (hr_pos : 0 < r) {s sHat : S} (hs : s ≠ sHat) (a aHat : Fin 2) (s' sHat' : S) :
    ctContArmStep G r s a sHat aHat s' sHat' ≤
      ctCoupledArmStep G r s aHat sHat aHat s' sHat' := by
  rw [ctContArmStep_apply]
  by_cases ha : a = aHat
  · subst ha; simp [ctDisArmStep_apply]
  · rw [ctCoupledArmStep_apply, ctCoupledArmStep_apply, ctDisArmStep_apply]
    simp only [hs, ha, false_and, ↓reduceIte]
    by_cases h1 : s' = s <;> by_cases h2 : sHat' = sHat
    · simp only [h1, h2, and_self, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      have hnn : 0 ≤ ctExitRate G s a / r := div_nonneg (hG.ctExitRate_nonneg s a) hr_pos.le
      rw [add_div, add_div]
      linarith
    · simp [h1, h2]
    · simp only [h1, h2, false_and, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_self]
      exact div_nonneg (hG.nonneg_of_ne s aHat h1) hr_pos.le
    · simp [h1, h2]

/-- Exact total mass of `ctDisArmStep G r s a sHat aHat` over `(s', sHat')`: equals
`(ctExitRate G s a + ctExitRate G s aHat) / r` when `a ≠ aHat` and `0` when `a = aHat`. -/
theorem sum_ctDisArmStep_eq (G : S → Fin 2 → S → ℝ) (r : ℝ)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    ∑ s' : S, ∑ sHat' : S, ctDisArmStep G r s a sHat aHat s' sHat' =
      if a ≠ aHat then (ctExitRate G s a + ctExitRate G s aHat) / r else 0 := by
  by_cases ha : a = aHat
  · simp [ctDisArmStep_apply, ha]
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    have hsum_real :
        ∑ s' : S, ∑ sHat' : S, (if s' ≠ s ∧ sHat' = sHat then G s a s' / r else 0) =
          ctExitRate G s a / r := by
      have hv (s' : S) :
          ∑ sHat' : S, (if s' ≠ s ∧ sHat' = sHat then G s a s' / r else 0) =
            if s' ≠ s then G s a s' / r else 0 := by
        rw [Finset.sum_eq_single sHat]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact (h (Finset.mem_univ sHat)).elim
      simp_rw [hv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
        ctExitRate_def, Finset.sum_div, ne_eq, not_true_eq_false, ite_false, zero_add]
      exact Finset.sum_congr rfl fun u hu ↦
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.ne_of_mem_erase hu)).elim
    by_cases hs : s = sHat
    · subst hs
      have hsplit (s' sHat' : S) :
          ctDisArmStep G r s a s aHat s' sHat' =
            (if s' ≠ s ∧ sHat' = s then G s a s' / r else 0) +
              (if s' = s ∧ sHat' ≠ s then G s aHat sHat' / r else 0) := by
        rw [ctDisArmStep_apply]
        simp only [ha, ↓reduceIte]
        by_cases h1 : s' = s <;> by_cases h2 : sHat' = s <;> simp [h1, h2]
      have hsum_virt :
          ∑ s' : S, ∑ sHat' : S, (if s' = s ∧ sHat' ≠ s then G s aHat sHat' / r else 0) =
            ctExitRate G s aHat / r := by
        rw [Finset.sum_comm]
        have hu (sHat' : S) :
            ∑ s' : S, (if s' = s ∧ sHat' ≠ s then G s aHat sHat' / r else 0) =
              if sHat' ≠ s then G s aHat sHat' / r else 0 := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro u _ hu; simp [hu]
          · intro h; exact (h (Finset.mem_univ s)).elim
        simp_rw [hu, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
          ctExitRate_def, Finset.sum_div, ne_eq, not_true_eq_false, ite_false, zero_add]
        exact Finset.sum_congr rfl fun v hv ↦
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.ne_of_mem_erase hv)).elim
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_real, hsum_virt, add_div]
    · have hsplit (s' sHat' : S) :
          ctDisArmStep G r s a sHat aHat s' sHat' =
            (if s' ≠ s ∧ sHat' = sHat then G s a s' / r else 0) +
              (if s' = s ∧ sHat' = sHat then ctExitRate G s aHat / r else 0) := by
        rw [ctDisArmStep_apply]
        simp only [ha, hs, ↓reduceIte]
        by_cases h1 : s' = s <;> by_cases h2 : sHat' = sHat <;> simp [h1, h2]
      have hsum_diag :
          ∑ s' : S, ∑ sHat' : S,
              (if s' = s ∧ sHat' = sHat then ctExitRate G s aHat / r else 0) =
            ctExitRate G s aHat / r := by
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single sHat]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact (h (Finset.mem_univ sHat)).elim
        · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
        · intro h; exact (h (Finset.mem_univ s)).elim
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_real, hsum_diag, add_div]

/-- $N$-arm single-coordinate disagreement-event step on arm `i`. -/
@[expose]
noncomputable def ftvaCTDisArmStep {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) : ℝ :=
  ∏ j : Fin N,
    if j = i then
      ctDisArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
    else if s' j = s j ∧ sHat' j = sHat j then 1 else 0

@[simp, grind =]
lemma ftvaCTDisArmStep_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTDisArmStep G γ_arm i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then
          ctDisArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0 := rfl

/-- $N$-arm single-coordinate continuation step on arm `i`. -/
@[expose]
noncomputable def ftvaCTContArmStep {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) : ℝ :=
  ∏ j : Fin N,
    if j = i then
      ctContArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
    else if s' j = s j ∧ sHat' j = sHat j then 1 else 0

@[simp, grind =]
lemma ftvaCTContArmStep_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTContArmStep G γ_arm i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then
          ctContArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0 := rfl

private lemma ftvaCTContArmStep_add_ftvaCTDisArmStep_eq {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (γ_arm : ℝ) (i : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (s' sHat' : Fin N → S) :
    ftvaCTContArmStep G γ_arm i s a sHat aHat s' sHat' +
        ftvaCTDisArmStep G γ_arm i s a sHat aHat s' sHat' =
      ftvaCTArmStep G γ_arm i s a sHat aHat s' sHat' := by
  have hrest_c :
      (∏ j ∈ Finset.univ.erase i,
        if j = i then
          ctContArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0) =
      ∏ j ∈ Finset.univ.erase i, if s' j = s j ∧ sHat' j = sHat j then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have hrest_d :
      (∏ j ∈ Finset.univ.erase i,
        if j = i then
          ctDisArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0) =
      ∏ j ∈ Finset.univ.erase i, if s' j = s j ∧ sHat' j = sHat j then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  have hrest_a :
      (∏ j ∈ Finset.univ.erase i,
        if j = i then
          ctCoupledArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0) =
      ∏ j ∈ Finset.univ.erase i, if s' j = s j ∧ sHat' j = sHat j then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [ftvaCTContArmStep_apply, ftvaCTDisArmStep_apply, ftvaCTArmStep_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl,
    hrest_c, hrest_d, hrest_a, ← add_mul, ctContArmStep_apply, sub_add_cancel]

private lemma sum_ftvaCTDisArmStep_eq {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTDisArmStep G γ_arm i s a sHat aHat s' sHat' =
      if a i ≠ aHat i then
        (ctExitRate G (s i) (a i) + ctExitRate G (s i) (aHat i)) / (2 * γ_arm)
      else 0 := by
  let g : Fin N → S → S → ℝ := fun j u v ↦
    if j = i then ctDisArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) u v
    else if u = s j ∧ v = sHat j then 1 else 0
  have h1 (s' : Fin N → S) :
      ∑ sHat' : Fin N → S, ftvaCTDisArmStep G γ_arm i s a sHat aHat s' sHat' =
        ∏ j : Fin N, ∑ v : S, g j (s' j) v :=
    (Fintype.prod_sum (fun j v ↦ g j (s' j) v)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u ↦ ∑ v : S, g j u v)]
  rw [Finset.prod_eq_single i]
  · dsimp only [g]
    simp only [↓reduceIte]
    exact sum_ctDisArmStep_eq G (2 * γ_arm) (s i) (a i) (sHat i) (aHat i)
  · intro j _ hji
    dsimp only [g]
    simp only [hji, ↓reduceIte]
    rw [Finset.sum_eq_single (s j)]
    · rw [Finset.sum_eq_single (sHat j)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma sum_ftvaCTContArmStep_coord {N : ℕ} (G : S → Fin 2 → S → ℝ) (γ_arm : ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (f : S × S → ℝ) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTContArmStep G γ_arm i s a sHat aHat s' sHat' * f (s' i, sHat' i) =
      ∑ u : S, ∑ v : S,
        ctContArmStep G (2 * γ_arm) (s i) (a i) (sHat i) (aHat i) u v * f (u, v) := by
  let g : Fin N → S → S → ℝ := fun j u v ↦
    (if j = i then ctContArmStep G (2 * γ_arm) (s j) (a j) (sHat j) (aHat j) u v
     else if u = s j ∧ v = sHat j then 1 else 0) * (if j = i then f (u, v) else 1)
  have hprod_g (s' sHat' : Fin N → S) :
      ftvaCTContArmStep G γ_arm i s a sHat aHat s' sHat' * f (s' i, sHat' i) =
        ∏ j : Fin N, g j (s' j) (sHat' j) := by
    dsimp only [g]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [ftvaCTContArmStep_apply]
  simp_rw [hprod_g]
  have h1 (s' : Fin N → S) :
      ∑ sHat' : Fin N → S, ∏ j : Fin N, g j (s' j) (sHat' j) =
        ∏ j : Fin N, ∑ v : S, g j (s' j) v :=
    (Fintype.prod_sum (fun j v ↦ g j (s' j) v)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u ↦ ∑ v : S, g j u v)]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hji
    dsimp only [g]
    simp only [hji, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (s j)]
    · rw [Finset.sum_eq_single (sHat j)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Disagreement-event sub-matrix for arm `i` extracted from `ftvaCTJointMatrix G π γ_arm sel`. -/
@[expose]
noncomputable def ctDisMatrix {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) : Matrix ((Fin N → S) × (Fin N → S)) ((Fin N → S) × (Fin N → S)) ℝ :=
  Matrix.of fun x y ↦
    (1 / (N : ℝ)) *
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π x.2 aHat *
          ftvaCTDisArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2

lemma ctDisMatrix_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) :
    ctDisMatrix G π γ_arm sel i =
      Matrix.of fun x y ↦
        (1 / (N : ℝ)) *
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π x.2 aHat *
              ftvaCTDisArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 := rfl

@[simp, grind =]
lemma ctDisMatrix_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x y : (Fin N → S) × (Fin N → S)) :
    ctDisMatrix G π γ_arm sel i x y =
      (1 / (N : ℝ)) *
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π x.2 aHat *
            ftvaCTDisArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 := rfl

/-- Continuation sub-matrix `ftvaCTJointMatrix - ctDisMatrix i` for arm `i`. -/
@[expose]
noncomputable def ctContMatrix {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) : Matrix ((Fin N → S) × (Fin N → S)) ((Fin N → S) × (Fin N → S)) ℝ :=
  ftvaCTJointMatrix G π γ_arm sel - ctDisMatrix G π γ_arm sel i

lemma ctContMatrix_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) :
    ctContMatrix G π γ_arm sel i =
      ftvaCTJointMatrix G π γ_arm sel - ctDisMatrix G π γ_arm sel i := rfl

@[simp, grind =]
lemma ctContMatrix_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x y : (Fin N → S) × (Fin N → S)) :
    ctContMatrix G π γ_arm sel i x y =
      ftvaCTJointMatrix G π γ_arm sel x y - ctDisMatrix G π γ_arm sel i x y := rfl

/-- Exact matrix decomposition `ctContMatrix i + ctDisMatrix i = ftvaCTJointMatrix`. -/
theorem ctContMatrix_add_ctDisMatrix_eq {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) (γ_arm : ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x y : (Fin N → S) × (Fin N → S)) :
    ctContMatrix G π γ_arm sel i x y + ctDisMatrix G π γ_arm sel i x y =
      ftvaCTJointMatrix G π γ_arm sel x y :=
  sub_add_cancel _ _

private lemma ctContMatrix_eq_expanded {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) (γ_arm : ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x y : (Fin N → S) × (Fin N → S)) :
    ctContMatrix G π γ_arm sel i x y =
      (1 / (N : ℝ)) *
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π x.2 aHat *
            ((∑ j ∈ Finset.univ.erase i,
                ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) +
              ftvaCTContArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) := by
  have hN : N ≠ 0 := (Fin.pos i).ne'
  rw [ctContMatrix_apply, ftvaCTJointMatrix_apply, ctDisMatrix_apply]
  have hjoint :
      ∑ aHat : Fin N → Fin 2,
          virtualActionDist π x.2 aHat *
            ftvaCTCoupledStateStep G γ_arm x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 =
        (1 / (N : ℝ)) *
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π x.2 aHat *
              ∑ j : Fin N, ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    simp only [ftvaCTCoupledStateStep_apply, hN, ↓reduceIte]
    ring
  rw [hjoint, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  rw [← mul_sub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsub := ftvaCTContArmStep_add_ftvaCTDisArmStep_eq G γ_arm i x.1
    (sel x.1 x.2 aHat) x.2 aHat y.1 y.2
  congr 1
  linarith

/-- Entrywise nonnegativity of `ctDisMatrix`. -/
theorem ctDisMatrix_nonneg {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {γ_arm : ℝ} (hγ_pos : 0 < γ_arm)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x y : (Fin N → S) × (Fin N → S)) :
    0 ≤ ctDisMatrix G π γ_arm sel i x y := by
  rw [ctDisMatrix_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun aHat _ ↦
    mul_nonneg ((isProbDist_virtualActionDist hπ x.2).nonneg aHat)
      (Finset.prod_nonneg fun j _ ↦ ?_))
  split_ifs
  · exact ctDisArmStep_nonneg hG (by linarith) _ _ _ _ _ _
  · exact zero_le_one
  · exact le_rfl

/-- Entrywise nonnegativity of `ctContMatrix` whenever `0 < γ_arm` and
`3 * maxExitRate G ≤ 2 * γ_arm`. -/
theorem ctContMatrix_nonneg {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {γ_arm : ℝ} (hγ_pos : 0 < γ_arm)
    (hγ : 3 * maxExitRate G ≤ 2 * γ_arm)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x y : (Fin N → S) × (Fin N → S)) :
    0 ≤ ctContMatrix G π γ_arm sel i x y := by
  have hγ_le : maxExitRate G ≤ γ_arm := by linarith [maxExitRate_nonneg G]
  rw [ctContMatrix_eq_expanded]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun aHat _ ↦
    mul_nonneg ((isProbDist_virtualActionDist hπ x.2).nonneg aHat) (add_nonneg ?_ ?_))
  · exact Finset.sum_nonneg fun j _ ↦
      ftvaCTArmStep_nonneg hG hγ_pos hγ_le j _ _ _ _ _ _
  · refine Finset.prod_nonneg fun j _ ↦ ?_
    split_ifs
    · exact ctContArmStep_nonneg hG (by linarith) hγ _ _ _ _ _ _
    · exact zero_le_one
    · exact le_rfl

/-- A good arm (`x.1 i = x.2 i`) cannot become state-disagreeing (`y.1 i ≠ y.2 i`) under
`ctContMatrix i`. -/
theorem ctContMatrix_eq_zero_of_eq_of_ne {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (π : Matrix S (Fin 2) ℝ) (γ_arm : ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) {x y : (Fin N → S) × (Fin N → S)}
    (hx : x.1 i = x.2 i) (hy : y.1 i ≠ y.2 i) :
    ctContMatrix G π γ_arm sel i x y = 0 := by
  rw [ctContMatrix_eq_expanded]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun aHat _ ↦ mul_eq_zero_of_right _ ?_)
  have hnot_eq : ¬(y.1 i = x.1 i ∧ y.2 i = x.2 i) := fun h ↦ hy (h.1.trans (hx.trans h.2.symm))
  have hsum_other :
      ∑ j ∈ Finset.univ.erase i,
          ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [ftvaCTArmStep_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, hnot_eq])
  have hcont_i :
      ftvaCTContArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 = 0 := by
    rw [ftvaCTContArmStep_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte]
    exact ctContArmStep_eq_zero_of_eq_of_ne G (2 * γ_arm) _ _ hx hy
  rw [hsum_other, hcont_i, add_zero]

/-- **Exact per-arm disagreement-rate identity:** summing `ctDisMatrix G π γ_arm sel i x y` over
all target joint states `y` equals `(1 / (2 * N * γ_arm))` times the expected disagreement event
rate of arm `i` at state `x`. -/
theorem sum_ctDisMatrix_eq {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (γ_arm : ℝ) (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (x : (Fin N → S) × (Fin N → S)) :
    ∑ y : (Fin N → S) × (Fin N → S), ctDisMatrix G π γ_arm sel i x y =
      (1 / (2 * (N : ℝ) * γ_arm)) *
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π x.2 aHat *
            (if sel x.1 x.2 aHat i ≠ aHat i then
              ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
            else 0) := by
  simp_rw [ctDisMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (aHat : Fin N → Fin 2) :
      ∑ y : (Fin N → S) × (Fin N → S),
          virtualActionDist π x.2 aHat *
            ftvaCTDisArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 =
        virtualActionDist π x.2 aHat *
          ((if sel x.1 x.2 aHat i ≠ aHat i then
              ctExitRate G (x.1 i) (sel x.1 x.2 aHat i) + ctExitRate G (x.1 i) (aHat i)
            else 0) / (2 * γ_arm)) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type, sum_ftvaCTDisArmStep_eq]
    split_ifs
    · rfl
    · simp
  simp_rw [hinner, ← mul_div_assoc, ← Finset.sum_div]
  ring

private lemma ctLeaderFollowerMatrix_mul_nat {N : ℕ} (hN : 0 < N) {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {γ : ℝ} (hγ : γ ≠ 0) (p q : S × S) :
    ctLeaderFollowerMatrix G π (2 * (N : ℝ) * γ) p q =
      (1 - 1 / (N : ℝ)) * (if p = q then 1 else 0) +
        (1 / (N : ℝ)) * ctLeaderFollowerMatrix G π (2 * γ) p q := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ (2 * (N : ℝ) * γ),
    ctLeaderFollowerMatrix_eq_uniformizedChain hG hπ (2 * γ),
    Matrix.uniformizedChain_apply, Matrix.uniformizedChain_apply, Matrix.one_apply]
  have hinv : (2 * (N : ℝ) * γ)⁻¹ = (1 / (N : ℝ)) * (2 * γ)⁻¹ := by
    field_simp [hN_ne, hγ]
  rw [hinv]
  by_cases hpq : p = q <;> simp only [hpq, ↓reduceIte] <;> ring

/-- **Coordinate projection inequality onto `ctLeaderFollowerMatrix`:** when `x.1 i ≠ x.2 i`, for
any nonnegative function `f : S × S → ℝ`, the one-step expectation of `f (y.1 i, y.2 i)` under
`ctContMatrix G π γ_arm sel i` is dominated by the leader-and-follower transition at the system
uniformization rate `2 * N * γ_arm`. -/
theorem sum_ctContMatrix_coord_le {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) {γ_arm : ℝ} (hγ_pos : 0 < γ_arm)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) {x : (Fin N → S) × (Fin N → S)} (hx : x.1 i ≠ x.2 i)
    {f : S × S → ℝ} (hf_nn : ∀ q, 0 ≤ f q) :
    ∑ y : (Fin N → S) × (Fin N → S),
        ctContMatrix G π γ_arm sel i x y * f (y.1 i, y.2 i) ≤
      ∑ q : S × S,
        ctLeaderFollowerMatrix G π (2 * (N : ℝ) * γ_arm) (x.1 i, x.2 i) q * f q := by
  have hN_pos : 0 < N := Fin.pos i
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hlhs :
      ∑ y : (Fin N → S) × (Fin N → S),
          ctContMatrix G π γ_arm sel i x y * f (y.1 i, y.2 i) =
        (1 - 1 / (N : ℝ)) * f (x.1 i, x.2 i) +
          (1 / (N : ℝ)) *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π x.2 aHat *
                ∑ u : S, ∑ v : S,
                  ctContArmStep G (2 * γ_arm) (x.1 i) (sel x.1 x.2 aHat i) (x.2 i) (aHat i)
                    u v * f (u, v) := by
    simp_rw [ctContMatrix_eq_expanded, mul_assoc, ← Finset.mul_sum]
    have hswap :
        ∑ y : (Fin N → S) × (Fin N → S),
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π x.2 aHat *
                (((∑ j ∈ Finset.univ.erase i,
                    ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) +
                  ftvaCTContArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) *
                  f (y.1 i, y.2 i)) =
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π x.2 aHat *
              ((((N : ℝ) - 1) * f (x.1 i, x.2 i)) +
                ∑ u : S, ∑ v : S,
                  ctContArmStep G (2 * γ_arm) (x.1 i) (sel x.1 x.2 aHat i) (x.2 i) (aHat i)
                    u v * f (u, v)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun aHat _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hother (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
            ∑ y : (Fin N → S) × (Fin N → S),
                ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2 *
                  f (y.1 i, y.2 i) =
              f (x.1 i, x.2 i) := by
          rw [Fintype.sum_prod_type,
            sum_ftvaCTArmStep_coord hG γ_arm j i x.1 (sel x.1 x.2 aHat) x.2 aHat
              (fun u v ↦ f (u, v))]
          simp [Finset.ne_of_mem_erase hj]
        rw [Finset.sum_congr rfl hother, Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hN_pos, Nat.cast_one]
      · rw [Fintype.sum_prod_type, sum_ftvaCTContArmStep_coord]
    have hreassoc :
        (1 / (N : ℝ)) *
            ∑ y : (Fin N → S) × (Fin N → S),
              (∑ aHat : Fin N → Fin 2,
                  virtualActionDist π x.2 aHat *
                    ((∑ j ∈ Finset.univ.erase i,
                        ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) +
                      ftvaCTContArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2)) *
                f (y.1 i, y.2 i) =
          (1 / (N : ℝ)) *
            ∑ y : (Fin N → S) × (Fin N → S),
              ∑ aHat : Fin N → Fin 2,
                virtualActionDist π x.2 aHat *
                  (((∑ j ∈ Finset.univ.erase i,
                      ftvaCTArmStep G γ_arm j x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) +
                    ftvaCTContArmStep G γ_arm i x.1 (sel x.1 x.2 aHat) x.2 aHat y.1 y.2) *
                    f (y.1 i, y.2 i)) := by
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun aHat _ ↦ mul_assoc _ _ _
    rw [hreassoc, hswap]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      (isProbDist_virtualActionDist hπ x.2).sum_eq_one, one_mul, mul_add]
    congr 1
    field_simp [hN_ne]
  have hrhs :
      ∑ q : S × S,
          ctLeaderFollowerMatrix G π (2 * (N : ℝ) * γ_arm) (x.1 i, x.2 i) q * f q =
        (1 - 1 / (N : ℝ)) * f (x.1 i, x.2 i) +
          (1 / (N : ℝ)) *
            ∑ aHat : Fin N → Fin 2,
              virtualActionDist π x.2 aHat *
                ∑ u : S, ∑ v : S,
                  ctCoupledArmStep G (2 * γ_arm) (x.1 i) (aHat i) (x.2 i) (aHat i) u v *
                    f (u, v) := by
    simp_rw [ctLeaderFollowerMatrix_mul_nat hN_pos hG hπ hγ_pos.ne', add_mul,
      Finset.sum_add_distrib]
    congr 1
    · simp
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      let g : Fin N → Fin 2 → ℝ := fun j b ↦
        π (x.2 j) b *
          (if j = i then
            ∑ u : S, ∑ v : S, ctCoupledArmStep G (2 * γ_arm) (x.1 i) b (x.2 i) b u v * f (u, v)
           else 1)
      have hprod_g (aHat : Fin N → Fin 2) :
          virtualActionDist π x.2 aHat *
              (∑ u : S, ∑ v : S,
                ctCoupledArmStep G (2 * γ_arm) (x.1 i) (aHat i) (x.2 i) (aHat i) u v * f (u, v)) =
            ∏ j : Fin N, g j (aHat j) := by
        dsimp only [g]
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp [virtualActionDist_apply]
      symm
      simp_rw [hprod_g, ← Fintype.prod_sum g]
      rw [Finset.prod_eq_single i]
      · dsimp only [g]
        simp only [↓reduceIte]
        rw [Fintype.sum_prod_type]
        simp_rw [ctLeaderFollowerMatrix_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      · intro j _ hji
        dsimp only [g]
        simp only [hji, ↓reduceIte, mul_one]
        exact hπ.row_sum (x.2 j)
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hlhs, hrhs]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun aHat _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_right
        (ctContArmStep_le_ctCoupledArmStep_of_ne hG (by linarith) hx _ _ u v) (hf_nn (u, v)))
      ((isProbDist_virtualActionDist hπ x.2).nonneg aHat)) (by positivity)) _
end CTDisagreementDecomposition

/-! ### Part 2: Continuous-Time Disagreement Survival Function and Leader-Follower Domination -/

section CTDisagreementSurvival
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- `k`-step survival probability (in uniformized steps at per-arm rate `ctTimerRate G`) of a
continuous-time disagreement period for arm `i` starting from joint state `y`. -/
@[expose]
noncomputable def ctArmDisagreeSurv {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) : ℕ → (Fin N → S) × (Fin N → S) → ℝ
  | 0, y => if y.1 i ≠ y.2 i then 1 else 0
  | k + 1, y =>
      if y.1 i ≠ y.2 i then
        ∑ y' : (Fin N → S) × (Fin N → S),
          ctContMatrix G π (ctTimerRate G) sel i y y' * ctArmDisagreeSurv G π sel i k y'
      else 0

@[simp, grind =]
lemma ctArmDisagreeSurv_zero {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (y : (Fin N → S) × (Fin N → S)) :
    ctArmDisagreeSurv G π sel i 0 y = if y.1 i ≠ y.2 i then 1 else 0 := rfl

@[simp, grind =]
lemma ctArmDisagreeSurv_succ {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (y : (Fin N → S) × (Fin N → S)) :
    ctArmDisagreeSurv G π sel i (k + 1) y =
      if y.1 i ≠ y.2 i then
        ∑ y' : (Fin N → S) × (Fin N → S),
          ctContMatrix G π (ctTimerRate G) sel i y y' * ctArmDisagreeSurv G π sel i k y'
      else 0 := rfl

/-- `ctArmDisagreeSurv` vanishes whenever arm `i` is state-synchronized (`y.1 i = y.2 i`). -/
theorem ctArmDisagreeSurv_eq_zero_of_eq {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) {y : (Fin N → S) × (Fin N → S)} (hy : y.1 i = y.2 i) :
    ctArmDisagreeSurv G π sel i k y = 0 := by
  cases k <;> simp [hy]

/-- Unconditional one-step recurrence for `ctArmDisagreeSurv`: holds for all `y` (including
synchronized states `y.1 i = y.2 i`, since `ctContMatrix i` never leaves the diagonal). -/
theorem ctArmDisagreeSurv_succ_eq_sum {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (y : (Fin N → S) × (Fin N → S)) :
    ctArmDisagreeSurv G π sel i (k + 1) y =
      ∑ y' : (Fin N → S) × (Fin N → S),
        ctContMatrix G π (ctTimerRate G) sel i y y' * ctArmDisagreeSurv G π sel i k y' := by
  rw [ctArmDisagreeSurv_succ]
  by_cases hy : y.1 i = y.2 i
  · simp only [ne_eq, hy, not_true_eq_false, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    by_cases hy' : y'.1 i = y'.2 i
    · rw [ctArmDisagreeSurv_eq_zero_of_eq G π sel i k hy', mul_zero]
    · rw [ctContMatrix_eq_zero_of_eq_of_ne G π (ctTimerRate G) sel i hy hy', zero_mul]
  · simp [hy]

/-- Nonnegativity of `ctArmDisagreeSurv`. -/
theorem ctArmDisagreeSurv_nonneg {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (y : (Fin N → S) × (Fin N → S)) :
    0 ≤ ctArmDisagreeSurv G π sel i k y := by
  induction k generalizing y with
  | zero => rw [ctArmDisagreeSurv_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [ctArmDisagreeSurv_succ]
    split_ifs
    · exact Finset.sum_nonneg fun y' _ ↦
        mul_nonneg (ctContMatrix_nonneg hG hπ (ctTimerRate_pos G)
          (three_mul_maxExitRate_le_two_mul_ctTimerRate G) sel i y y') (ih y')
    · exact le_rfl

/-- `k`-step synchronization survival probability of the continuous-time leader-and-follower chain
`ctLeaderFollowerMatrix G π Γ` at uniformization rate `Γ`. -/
@[expose]
noncomputable def ctLFSyncSurv (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (Γ : ℝ) :
    ℕ → S × S → ℝ
  | 0, p => if p.1 = p.2 then 0 else 1
  | k + 1, p =>
      if p.1 = p.2 then 0
      else ∑ q : S × S, ctLeaderFollowerMatrix G π Γ p q * ctLFSyncSurv G π Γ k q

@[simp, grind =]
lemma ctLFSyncSurv_zero (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (Γ : ℝ) (p : S × S) :
    ctLFSyncSurv G π Γ 0 p = if p.1 = p.2 then 0 else 1 := rfl

@[simp, grind =]
lemma ctLFSyncSurv_succ (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (Γ : ℝ)
    (k : ℕ) (p : S × S) :
    ctLFSyncSurv G π Γ (k + 1) p =
      if p.1 = p.2 then 0
      else ∑ q : S × S, ctLeaderFollowerMatrix G π Γ p q * ctLFSyncSurv G π Γ k q := rfl

/-- Nonnegativity of `ctLFSyncSurv` whenever `0 < Γ` and `2 * maxExitRate G ≤ Γ`. -/
theorem ctLFSyncSurv_nonneg {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {Γ : ℝ} (hΓ_pos : 0 < Γ) (hΓ_le : 2 * maxExitRate G ≤ Γ) (k : ℕ) (p : S × S) :
    0 ≤ ctLFSyncSurv G π Γ k p := by
  induction k generalizing p with
  | zero => rw [ctLFSyncSurv_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [ctLFSyncSurv_succ]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun q _ ↦
        mul_nonneg ((isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hΓ_pos hΓ_le).nonneg p q)
          (ih q)

/-- **Survival domination (Lemma 10 core):** for every arm `i : Fin N`, step count `k : ℕ`, and
joint state `y`, `ctArmDisagreeSurv G π sel i k y ≤ ctLFSyncSurv G π (2 * N * ctTimerRate G) k
(y.1 i, y.2 i)`. -/
theorem ctArmDisagreeSurv_le_ctLFSyncSurv {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (k : ℕ) (y : (Fin N → S) × (Fin N → S)) :
    ctArmDisagreeSurv G π sel i k y ≤
      ctLFSyncSurv G π (2 * (N : ℝ) * ctTimerRate G) k (y.1 i, y.2 i) := by
  have hN_pos : 0 < N := Fin.pos i
  have hΓ_pos : 0 < 2 * (N : ℝ) * ctTimerRate G := by
    have hγ := ctTimerRate_pos G
    positivity
  have hΓ_le : 2 * maxExitRate G ≤ 2 * (N : ℝ) * ctTimerRate G :=
    two_mul_maxExitRate_le_two_mul_nat_mul_ctTimerRate hN_pos G
  induction k generalizing y with
  | zero =>
    rw [ctArmDisagreeSurv_zero, ctLFSyncSurv_zero]
    by_cases hy : y.1 i = y.2 i <;> simp [hy]
  | succ k ih =>
    rw [ctArmDisagreeSurv_succ, ctLFSyncSurv_succ]
    by_cases hy : y.1 i = y.2 i
    · simp [hy]
    · simp only [ne_eq, hy, not_false_eq_true, ↓reduceIte]
      calc ∑ y' : (Fin N → S) × (Fin N → S),
            ctContMatrix G π (ctTimerRate G) sel i y y' * ctArmDisagreeSurv G π sel i k y'
          ≤ ∑ y' : (Fin N → S) × (Fin N → S),
              ctContMatrix G π (ctTimerRate G) sel i y y' *
                ctLFSyncSurv G π (2 * (N : ℝ) * ctTimerRate G) k (y'.1 i, y'.2 i) :=
            Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (ih y')
              (ctContMatrix_nonneg hG hπ (ctTimerRate_pos G)
                (three_mul_maxExitRate_le_two_mul_ctTimerRate G) sel i y y')
        _ ≤ ∑ q : S × S,
              ctLeaderFollowerMatrix G π (2 * (N : ℝ) * ctTimerRate G) (y.1 i, y.2 i) q *
                ctLFSyncSurv G π (2 * (N : ℝ) * ctTimerRate G) k q :=
            sum_ctContMatrix_coord_le hG hπ (ctTimerRate_pos G) sel i hy
              (ctLFSyncSurv_nonneg hG hπ hΓ_pos hΓ_le k)

section CTSyncSurvHasSum
variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma ctHittingAfter_zero_eq_one_of_notMem {α : Type*} {A : Set α} {w : ℕ → α}
    (hw : w 0 ∉ A) :
    MeasureTheory.hittingAfter (fun n u ↦ u n) A 0 w =
      MeasureTheory.hittingAfter (fun n u ↦ u n) A 1 w := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [MeasureTheory.hittingAfter_le_iff (i := m), MeasureTheory.hittingAfter_le_iff (i := m)]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hj⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hj⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · exact absurd hj hw
  · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hj⟩

private lemma ctWithTop_lt_coe_succ_iff {x : WithTop ℕ} {m : ℕ} :
    x < ((m + 1 : ℕ) : WithTop ℕ) ↔ x ≤ (m : WithTop ℕ) := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe r => exact WithTop.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithTop.coe_le_coe.symm)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma coe_one_le_ctSyncSteps_iff (ω : ℕ → S × S) :
    ((1 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S ω ↔ ω 0 ∉ ctSyncSet S := by
  rw [ctSyncSteps_apply]
  refine ⟨fun hle hmem ↦ ?_, fun hnot ↦ ?_⟩
  · have h0 : MeasureTheory.hittingAfter (fun n w ↦ w n) (ctSyncSet S) 0 ω = 0 :=
      le_bot_iff.mp (MeasureTheory.hittingAfter_le_of_mem le_rfl hmem)
    rw [h0] at hle; exact absurd (WithTop.coe_le_coe.mp hle) (by omega)
  · by_contra hnotle
    have h0 := ctWithTop_lt_coe_succ_iff.mp (lt_of_not_ge hnotle)
    obtain ⟨j, ⟨_, hj0⟩, hjmem⟩ := (MeasureTheory.hittingAfter_le_iff (i := 0)).mp h0
    obtain rfl : j = 0 := by omega
    exact hnot hjmem

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
private lemma coe_succ_succ_le_ctSyncSteps_iff (k : ℕ) (ω : ℕ → S × S) :
    ((k + 2 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S ω ↔
      ω 0 ∉ ctSyncSet S ∧ ((k + 1 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S (shift (S × S) ω) := by
  by_cases h0 : ω 0 ∈ ctSyncSet S
  · have hs0 : ctSyncSteps S ω = 0 :=
      le_bot_iff.mp (MeasureTheory.hittingAfter_le_of_mem le_rfl h0)
    rw [hs0]; refine iff_of_false (fun hle ↦ ?_) (fun h ↦ h.1 h0)
    have : k + 2 ≤ 0 := WithTop.coe_le_coe.mp hle; omega
  · have h01 : ctSyncSteps S ω = 1 + ctSyncSteps S (shift (S × S) ω) := by
      rw [ctSyncSteps_apply, ctHittingAfter_zero_eq_one_of_notMem h0,
        Kernel.hittingAfter_one_eq_one_add_shift, ctSyncSteps_apply]
    rw [h01]; simp only [h0, not_false_eq_true, true_and]
    induction ctSyncSteps S (shift (S × S) ω) using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      exact WithTop.coe_le_coe.trans
        ((show k + 2 ≤ 1 + m ↔ k + 1 ≤ m by omega).trans WithTop.coe_le_coe.symm)

/-- Under `markovChainLaw (Measure.dirac p) (ctLeaderFollowerKernel hG hπ hΓ_pos hΓ_le)`, the
probability that `(k + 1 : WithTop ℕ) ≤ ctSyncSteps S ω` equals
`ENNReal.ofReal (ctLFSyncSurv G π Γ k p)`. -/
theorem markovChainLaw_coe_succ_le_ctSyncSteps_eq {G : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} {Γ : ℝ} (hG : IsCTMDPRateKernel G) (hπ : IsStochasticMatrix π)
    (hΓ_pos : 0 < Γ) (hΓ_le : 2 * maxExitRate G ≤ Γ) (k : ℕ) (p : S × S) :
    markovChainLaw (Measure.dirac p) (ctLeaderFollowerKernel hG hπ hΓ_pos hΓ_le)
        {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S ω} =
      ENNReal.ofReal (ctLFSyncSurv G π Γ k p) := by
  let κ := ctLeaderFollowerKernel hG hπ hΓ_pos hΓ_le
  induction k generalizing p with
  | zero =>
    have hset : {ω : ℕ → S × S | ((0 + 1 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S ω} =
        {ω | ω 0 ∉ ctSyncSet S} := Set.ext coe_one_le_ctSyncSteps_iff
    rw [hset, ctLFSyncSurv_zero]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte, ENNReal.ofReal_zero]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self p] with ω hω hmem using (hω ▸ hmem) hp
    · simp only [hp, ↓reduceIte, ENNReal.ofReal_one]
      have hae : {ω : ℕ → S × S | ω 0 ∉ ctSyncSet S} =ᵐ[markovChainLaw (Measure.dirac p) κ]
          Set.univ := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [κ.ae_eval_zero_eq_self p] with ω hω
        exact ⟨fun _ ↦ trivial, fun _ ↦ hω.symm ▸ hp⟩
      rw [measure_congr hae, measure_univ]
  | succ k ih =>
    rw [ctLFSyncSurv_succ]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte, ENNReal.ofReal_zero]
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [κ.ae_eval_zero_eq_self p] with ω hω hmem
      exact (hω ▸ ((coe_succ_succ_le_ctSyncSteps_iff k ω).mp hmem).1) hp
    · simp only [hp, ↓reduceIte]
      let F : Set (ℕ → S × S) := {w | ((k + 1 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S w}
      have hF_meas : MeasurableSet F :=
        (measurableSet_Ici : MeasurableSet (Set.Ici _)).preimage
          isStoppingTime_ctSyncSteps.measurable'
      have hae : {ω : ℕ → S × S | ((k + 1 + 1 : ℕ) : WithTop ℕ) ≤ ctSyncSteps S ω} =ᵐ[
          markovChainLaw (Measure.dirac p) κ] (shift (S × S))^[1] ⁻¹' F := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [κ.ae_eval_zero_eq_self p] with ω hω
        exact ⟨fun hmem ↦ ((coe_succ_succ_le_ctSyncSteps_iff k ω).mp hmem).2,
          fun hmem ↦ (coe_succ_succ_le_ctSyncSteps_iff k ω).mpr ⟨hω.symm ▸ hp, hmem⟩⟩
      rw [measure_congr hae, ← Measure.map_apply (measurable_shift_iterate 1) hF_meas,
        Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
        Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hF_meas κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
      have hst := isStochasticMatrix_ctLeaderFollowerMatrix hG hπ hΓ_pos hΓ_le
      rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦
        mul_nonneg (hst.nonneg p q) (ctLFSyncSurv_nonneg hG hπ hΓ_pos hΓ_le k q)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Kernel.markovChainKernel_apply, ih q,
        show κ p {q} = ENNReal.ofReal (ctLeaderFollowerMatrix G π Γ p q) from
          ctLeaderFollowerKernel_apply_singleton hG hπ hΓ_pos hΓ_le p q,
        ENNReal.ofReal_mul (hst.nonneg p q), mul_comm]

/-- Under `HasCTFiniteSyncTime hG hπ`, `k ↦ ctLFSyncSurv G π Γ k p` sums to
`ctRealMeanSyncStepsAt hG hπ hΓ_pos hΓ_le p`. -/
theorem hasSum_ctLFSyncSurv {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    {Γ : ℝ} (hΓ_pos : 0 < Γ) (hΓ_le : 2 * maxExitRate G ≤ Γ) (p : S × S) :
    HasSum (fun k : ℕ ↦ ctLFSyncSurv G π Γ k p)
      (ctRealMeanSyncStepsAt hG hπ hΓ_pos hΓ_le p) := by
  have htsum : ctMeanSyncStepsAt hG hπ hΓ_pos hΓ_le p =
      ∑' k : ℕ, ENNReal.ofReal (ctLFSyncSurv G π Γ k p) := by
    rw [ctMeanSyncStepsAt_apply, Kernel.meanSetHittingTime_def]
    simp_rw [← ctSyncSteps_apply]
    rw [lintegral_toENNReal_eq_tsum_measure_ge_succ _ isStoppingTime_ctSyncSteps.measurable']
    exact tsum_congr fun k ↦ markovChainLaw_coe_succ_le_ctSyncSteps_eq hG hπ hΓ_pos hΓ_le k p
  have hne_top : (∑' k : ℕ, ENNReal.ofReal (ctLFSyncSurv G π Γ k p)) ≠ ⊤ :=
    htsum ▸ ((hasCTFiniteSyncTime_iff_at_rate hG hπ hΓ_pos hΓ_le).mp hSync p).ne
  let g : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (ctLFSyncSurv G π Γ k p)
  have hg_coe (k : ℕ) : (g k : ℝ≥0∞) = ENNReal.ofReal (ctLFSyncSurv G π Γ k p) := rfl
  have hg_real (k : ℕ) : (g k : ℝ) = ctLFSyncSurv G π Γ k p :=
    Real.coe_toNNReal _ (ctLFSyncSurv_nonneg hG hπ hΓ_pos hΓ_le k p)
  have hsum_nn : Summable g :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [hg_coe] using hne_top)
  have hhas : HasSum (fun k ↦ (g k : ℝ)) ((∑' k, g k : ℝ≥0) : ℝ) :=
    NNReal.hasSum_coe.mpr hsum_nn.hasSum
  simp_rw [hg_real] at hhas
  convert hhas using 1
  rw [ctRealMeanSyncStepsAt_apply, htsum]
  simp_rw [← hg_coe, ← ENNReal.coe_tsum hsum_nn, ENNReal.coe_toReal]

/-- Under `HasCTFiniteSyncTime hG hπ`, `k ↦ ctArmDisagreeSurv G π sel i k y` is summable. -/
theorem summable_ctArmDisagreeSurv {N : ℕ} {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (y : (Fin N → S) × (Fin N → S)) :
    Summable (fun k : ℕ ↦ ctArmDisagreeSurv G π sel i k y) := by
  have hN_pos : 0 < N := Fin.pos i
  have hΓ_pos : 0 < 2 * (N : ℝ) * ctTimerRate G := by
    have hγ := ctTimerRate_pos G; positivity
  have hΓ_le : 2 * maxExitRate G ≤ 2 * (N : ℝ) * ctTimerRate G :=
    two_mul_maxExitRate_le_two_mul_nat_mul_ctTimerRate hN_pos G
  exact Summable.of_nonneg_of_le (fun k ↦ ctArmDisagreeSurv_nonneg hG hπ sel i k y)
    (fun k ↦ ctArmDisagreeSurv_le_ctLFSyncSurv hG hπ sel i k y)
    (hasSum_ctLFSyncSurv hSync hΓ_pos hΓ_le (y.1 i, y.2 i)).summable

/-- **Expected continuous-time disagreement-period duration bound (in uniformized steps):**
`∑' k, ctArmDisagreeSurv G π sel i k y ≤ (2 * N * ctTimerRate G) * ctMaxMeanSyncTime hG hπ`. -/
theorem tsum_ctArmDisagreeSurv_le {N : ℕ} {G : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    {hG : IsCTMDPRateKernel G} {hπ : IsStochasticMatrix π} (hSync : HasCTFiniteSyncTime hG hπ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (i : Fin N) (y : (Fin N → S) × (Fin N → S)) :
    (∑' k : ℕ, ctArmDisagreeSurv G π sel i k y) ≤
      (2 * (N : ℝ) * ctTimerRate G) * ctMaxMeanSyncTime hG hπ := by
  have hN_pos : 0 < N := Fin.pos i
  have hΓ_pos : 0 < 2 * (N : ℝ) * ctTimerRate G := by
    have hγ := ctTimerRate_pos G; positivity
  have hΓ_le : 2 * maxExitRate G ≤ 2 * (N : ℝ) * ctTimerRate G :=
    two_mul_maxExitRate_le_two_mul_nat_mul_ctTimerRate hN_pos G
  calc ∑' k : ℕ, ctArmDisagreeSurv G π sel i k y
      ≤ ∑' k : ℕ, ctLFSyncSurv G π (2 * (N : ℝ) * ctTimerRate G) k (y.1 i, y.2 i) :=
        Summable.tsum_le_tsum (fun k ↦ ctArmDisagreeSurv_le_ctLFSyncSurv hG hπ sel i k y)
          (summable_ctArmDisagreeSurv hSync sel i y)
          (hasSum_ctLFSyncSurv hSync hΓ_pos hΓ_le (y.1 i, y.2 i)).summable
    _ = ctRealMeanSyncStepsAt hG hπ hΓ_pos hΓ_le (y.1 i, y.2 i) :=
        (hasSum_ctLFSyncSurv hSync hΓ_pos hΓ_le (y.1 i, y.2 i)).tsum_eq
    _ = (2 * (N : ℝ) * ctTimerRate G) * ctRealMeanSyncTime hG hπ (y.1 i, y.2 i) := by
        rw [ctRealMeanSyncTime_eq_at_rate hSync hΓ_pos hΓ_le (y.1 i, y.2 i),
          mul_div_cancel₀ _ hΓ_pos.ne']
    _ ≤ (2 * (N : ℝ) * ctTimerRate G) * ctMaxMeanSyncTime hG hπ :=
        mul_le_mul_of_nonneg_left (ctRealMeanSyncTime_le_ctMaxMeanSyncTime hSync _) hΓ_pos.le
end CTSyncSurvHasSum
end CTDisagreementSurvival

end Papers.arxiv_2306_00196
