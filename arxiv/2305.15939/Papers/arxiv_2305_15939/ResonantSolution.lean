module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Ambre Chabert, https://arxiv.org/abs/2305.15939 (v2, (c) 2024 authors,
   CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without warranties; no author
   endorsement implied (see README.md). -/
public import Papers.arxiv_2305_15939.MatrixTransfer
public import Papers.arxiv_2305_15939.PotentialSobolev

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Resonant Chain Solution, Lattice Lift, and Oscillatory Integrals

This module constructs the exact global $C^\infty$ solution `(resP, resS)` to the reduced resonant
chain, lifts it to the $\mathbb{Z}^2$-indexed resonant frequency system
$(\mathcal{RFS})$ solution `resA`, establishes $\ell^2$ conservation and high-frequency energy
propagation, and proves the Section 4.2 oscillatory integral and integration-by-parts bounds from
`main.tex`.

## Main declarations

* **Resonant chain solution**: `Papers.arxiv_2305_15939.resStageVec`,
  `Papers.arxiv_2305_15939.resS`, `Papers.arxiv_2305_15939.resP`,
  `Papers.arxiv_2305_15939.res_substep1`, `Papers.arxiv_2305_15939.res_substep2`,
  `Papers.arxiv_2305_15939.res_substep3`, `Papers.arxiv_2305_15939.res_stageTime`,
  `Papers.arxiv_2305_15939.res_midTime1`, `Papers.arxiv_2305_15939.res_midTime2`,
  `Papers.arxiv_2305_15939.abs_resP_le_one`, `Papers.arxiv_2305_15939.abs_resS_le_one`,
  `Papers.arxiv_2305_15939.sum_sq_res_stage`, `Papers.arxiv_2305_15939.hasDerivAt_resP`,
  `Papers.arxiv_2305_15939.hasDerivAt_resS`, `Papers.arxiv_2305_15939.contDiff_resP`,
  `Papers.arxiv_2305_15939.contDiff_resS`.
* **Lattice resonant solution**: `Papers.arxiv_2305_15939.resA`,
  `Papers.arxiv_2305_15939.contDiff_resA`, `Papers.arxiv_2305_15939.norm_resA_le_one`,
  `Papers.arxiv_2305_15939.resA_eq_zero_of_notMem_finsetE`,
  `Papers.arxiv_2305_15939.sum_norm_resA_sq`, `Papers.arxiv_2305_15939.normZ_resM_sub_resL`,
  `Papers.arxiv_2305_15939.resA_eq_zero_of_normZ_lt`,
  `Papers.arxiv_2305_15939.exists_norm_resA_ge`, `Papers.arxiv_2305_15939.hasDerivAt_resA`.
* **Oscillatory integrals & active-mode localization**:
  `Papers.arxiv_2305_15939.norm_integral_transferExpMat_bumpUnit_exp_le`,
  `Papers.arxiv_2305_15939.exists_norm_integral_resA_exp_le`,
  `Papers.arxiv_2305_15939.exists_norm_integral_resA_mul_potR_exp_le`,
  `Papers.arxiv_2305_15939.integral_resA_mul_potR_exp_eq_zero_of_stageTime_le`,
  `Papers.arxiv_2305_15939.activeModeFinset`,
  `Papers.arxiv_2305_15939.card_activeModeFinset_le`,
  `Papers.arxiv_2305_15939.resA_mul_potR_eq_zero_of_notMem_activeModeFinset`,
  `Papers.arxiv_2305_15939.resA_mul_potR_one_erratum_witness`.

## Source correspondence

* `main.tex`:
  * Sec. 2.1–2.2 $(\mathcal{RFS})$ (l. 187, l. 792) and chain ODE `\label{eqchill}` (l. 247).
  * Sec. 3.3 explicit multi-stage resonant cascade `(p_k, s_k)` (ll. 564–757) and
    Remark `\label{behavioura}` (ll. 759–761).
  * Sec. 4.2 non-resonant forcing oscillatory bounds and integration by parts (ll. 828–890).
  * Sec. 5.2 high-frequency support and norm lower bound (l. 977).

## Formalization Notes

* **Erratum 3b (`main.tex`, l. 830)**: the paper states that $a_m(s) v_{\pm l_k}(s) = 0$ outside
  $E_k = \{m_k, m_k - l_k, m_{k+1}, m_{k+1} - l_{k+1}, m_{k+2}\}$. In fact, for $k \ge 1$,
  $r_k(s)$ is active on Substep 2 of Stage $k - 1$ (`(midTime1 (k - 1), midTime2 (k - 1))`), where
  $s_{k-1}(s) = \frac{1}{\sqrt{2}} \neq 0$, so $m = m_{k-1} - l_{k-1} \notin E_k$ also satisfies
  $a_m(s) r_k(s) \neq 0$ (`resA_mul_potR_one_erratum_witness`). Enlarging $E_k$ by at most this
  single mode (`activeModeFinset k`, cardinality $\le 6$) restores exact localization
  (`resA_mul_potR_eq_zero_of_notMem_activeModeFinset`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped Matrix

/-! ### 1. Potential Checkpoint Vanishing and Explicit Chain Solution `(resP, resS)` -/

/-- For every `k : ℕ`, `potR k` vanishes on `[stageTime (k + 1), ∞)`. -/
theorem potR_eq_zero_of_stageTime_succ_le {k : ℕ} {t : ℝ} (ht : stageTime (k + 1) ≤ t) :
    potR k t = 0 := by
  cases k with
  | zero => exact potR_zero_of_notMem (Or.inr ht)
  | succ n => exact potR_succ_of_notMem n (Or.inr ht)

private lemma activePotIdx_eq_of_mem_stage {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico (stageTime n) (stageTime (n + 1))) :
    activePotIdx t = if midTime1 n < t ∧ t < midTime2 n then n + 1 else n := by
  have ht0 : 0 ≤ t := (stageTime_nonneg n).trans ht.1
  have hidx : stageIdx t = n := (stageIdx_eq_iff ht0 n).mpr ht
  simp [activePotIdx_def, hidx, ht0]

/-- Every potential mode `potR k` vanishes at every stage boundary `stageTime n`. -/
@[simp, grind =]
theorem potR_stageTime (k n : ℕ) : potR k (stageTime n) = 0 := by
  by_cases hkn : k = n
  · subst hkn; rw [potR_eq_on_substep1 k le_rfl (stageTime_lt_midTime1 k).le,
      bumpUnit_eq_zero_of_le (two_le_midTime1_sub_stageTime k) le_rfl]
  · have hact : activePotIdx (stageTime n) = n := by
      rw [activePotIdx_eq_of_mem_stage ⟨le_rfl, stageTime_strictMono (Nat.lt_succ_self n)⟩]
      simp [not_lt.mpr (stageTime_lt_midTime1 n).le]
    exact potR_eq_zero_of_ne_activePotIdx (stageTime n) (hact.symm ▸ hkn)

/-- Every potential mode `potR k` vanishes at every first checkpoint `midTime1 n`. -/
@[simp, grind =]
theorem potR_midTime1 (k n : ℕ) : potR k (midTime1 n) = 0 := by
  by_cases hkn : k = n
  · subst hkn; rw [potR_eq_on_substep1 k (stageTime_lt_midTime1 k).le le_rfl,
      bumpUnit_eq_zero_of_ge (two_le_midTime1_sub_stageTime k) le_rfl]
  · have hact : activePotIdx (midTime1 n) = n := by
      rw [activePotIdx_eq_of_mem_stage ⟨(stageTime_lt_midTime1 n).le,
        (midTime1_lt_midTime2 n).trans (midTime2_lt_stageTime_succ n)⟩]; simp
    exact potR_eq_zero_of_ne_activePotIdx (midTime1 n) (hact.symm ▸ hkn)

/-- Every potential mode `potR k` vanishes at every second checkpoint `midTime2 n`. -/
@[simp, grind =]
theorem potR_midTime2 (k n : ℕ) : potR k (midTime2 n) = 0 := by
  by_cases hkn : k = n
  · subst hkn; rw [potR_eq_on_substep3 k le_rfl,
      bumpUnit_eq_zero_of_le (two_le_stageTime_succ_sub_midTime2 k) le_rfl]
  · have hact : activePotIdx (midTime2 n) = n := by
      rw [activePotIdx_eq_of_mem_stage
        ⟨((stageTime_lt_midTime1 n).trans (midTime1_lt_midTime2 n)).le,
          midTime2_lt_stageTime_succ n⟩]; simp
    exact potR_eq_zero_of_ne_activePotIdx (midTime2 n) (hact.symm ▸ hkn)

private lemma potR_eq_zero_on_substep1 {n j : ℕ} (hjn : j ≠ n) {t : ℝ}
    (ht : t ∈ Icc (stageTime n) (midTime1 n)) : potR j t = 0 := by
  have hact : activePotIdx t = n := by
    rw [activePotIdx_eq_of_mem_stage
      ⟨ht.1, ht.2.trans_lt ((midTime1_lt_midTime2 n).trans (midTime2_lt_stageTime_succ n))⟩]
    simp [not_lt.mpr ht.2]
  exact potR_eq_zero_of_ne_activePotIdx t (hact.symm ▸ hjn)

private lemma potR_eq_zero_on_substep2 {n j : ℕ} (hjn : j ≠ n + 1) {t : ℝ}
    (ht : t ∈ Icc (midTime1 n) (midTime2 n)) : potR j t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlo
  · exact potR_midTime1 j n
  · rcases eq_or_lt_of_le ht.2 with rfl | hhi
    · exact potR_midTime2 j n
    · have hact : activePotIdx t = n + 1 := by
        rw [activePotIdx_eq_of_mem_stage
          ⟨((stageTime_lt_midTime1 n).trans hlo).le, hhi.trans (midTime2_lt_stageTime_succ n)⟩]
        simp [hlo, hhi]
      exact potR_eq_zero_of_ne_activePotIdx t (hact.symm ▸ hjn)

private lemma potR_eq_zero_on_substep3 {n j : ℕ} (hjn : j ≠ n) {t : ℝ}
    (ht : t ∈ Icc (midTime2 n) (stageTime (n + 1))) : potR j t = 0 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hhi
  · exact potR_stageTime j (n + 1)
  · have hact : activePotIdx t = n := by
      rw [activePotIdx_eq_of_mem_stage
        ⟨((stageTime_lt_midTime1 n).trans (midTime1_lt_midTime2 n)).le.trans ht.1, hhi⟩]
      simp [not_lt.mpr ht.1]
    exact potR_eq_zero_of_ne_activePotIdx t (hact.symm ▸ hjn)

/-- Stage-`k` propagator trajectory for `(resP (k + 1), resP k, resS k)` across Stage `k`. -/
def resStageVec (k : ℕ) (t : ℝ) : Fin 3 → ℝ :=
  if t ≤ midTime1 k then (transferExpMat (∫ τ in (stageTime k)..t, potR k τ)).mulVec move1Init
  else if t ≤ midTime2 k then
    ![(transferExpMat (∫ τ in (midTime1 k)..t, potR (k + 1) τ)).mulVec ![0, 1 / Real.sqrt 2, 0] 1,
      0, 1 / Real.sqrt 2]
  else (transferExpMat (∫ τ in (midTime2 k)..t, potR k τ)).mulVec ![0, 0, 1 / Real.sqrt 2]

/-- Definitional formula for `resStageVec`. -/
theorem resStageVec_def (k : ℕ) (t : ℝ) :
    resStageVec k t =
      if t ≤ midTime1 k then (transferExpMat (∫ τ in (stageTime k)..t, potR k τ)).mulVec move1Init
      else if t ≤ midTime2 k then
        ![(transferExpMat (∫ τ in (midTime1 k)..t, potR (k + 1) τ)).mulVec
            ![0, 1 / Real.sqrt 2, 0] 1, 0, 1 / Real.sqrt 2]
      else (transferExpMat (∫ τ in (midTime2 k)..t, potR k τ)).mulVec
        ![0, 0, 1 / Real.sqrt 2] := rfl

/-- Explicit secondary resonant mode trajectory `resS k t` ($s_k(t)$). -/
def resS : ℕ → ℝ → ℝ
  | 0, t => resStageVec 0 t 2
  | n + 1, t =>
      if t ≤ midTime1 n then 0
      else if t ≤ midTime2 n then
        (transferExpMat (∫ τ in (midTime1 n)..t, potR (n + 1) τ)).mulVec ![0, 1 / Real.sqrt 2, 0] 2
      else if t ≤ stageTime (n + 1) then 1 / 2
      else resStageVec (n + 1) t 2

/-- Definitional formula for `resS 0`. -/
theorem resS_zero_def (t : ℝ) : resS 0 t = resStageVec 0 t 2 := rfl

/-- Definitional formula for `resS (n + 1)`. -/
theorem resS_succ_def (n : ℕ) (t : ℝ) :
    resS (n + 1) t =
      if t ≤ midTime1 n then 0
      else if t ≤ midTime2 n then
        (transferExpMat (∫ τ in (midTime1 n)..t, potR (n + 1) τ)).mulVec ![0, 1 / Real.sqrt 2, 0] 2
      else if t ≤ stageTime (n + 1) then 1 / 2
      else resStageVec (n + 1) t 2 := rfl

/-- Explicit primary resonant mode trajectory `resP k t` ($p_k(t)$). -/
def resP : ℕ → ℝ → ℝ
  | 0, t => resStageVec 0 t 1
  | 1, t => if t ≤ stageTime 1 then resStageVec 0 t 0 else resStageVec 1 t 1
  | n + 2, t =>
      if t ≤ midTime1 n then 0
      else if t ≤ midTime2 n then
        (transferExpMat (∫ τ in (midTime1 n)..t, potR (n + 1) τ)).mulVec ![0, 1 / Real.sqrt 2, 0] 0
      else if t ≤ stageTime (n + 1) then 1 / 2
      else if t ≤ stageTime (n + 2) then resStageVec (n + 1) t 0
      else resStageVec (n + 2) t 1

/-- Definitional formula for `resP 0`. -/
theorem resP_zero_def (t : ℝ) : resP 0 t = resStageVec 0 t 1 := rfl

/-- Definitional formula for `resP 1`. -/
theorem resP_one_def (t : ℝ) :
    resP 1 t = if t ≤ stageTime 1 then resStageVec 0 t 0 else resStageVec 1 t 1 := rfl

/-- Definitional formula for `resP (n + 2)`. -/
theorem resP_add_two_def (n : ℕ) (t : ℝ) :
    resP (n + 2) t =
      if t ≤ midTime1 n then 0
      else if t ≤ midTime2 n then
        (transferExpMat (∫ τ in (midTime1 n)..t, potR (n + 1) τ)).mulVec ![0, 1 / Real.sqrt 2, 0] 0
      else if t ≤ stageTime (n + 1) then 1 / 2
      else if t ≤ stageTime (n + 2) then resStageVec (n + 1) t 0
      else resStageVec (n + 2) t 1 := rfl

private lemma integral_potR_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    ∫ τ in (0 : ℝ)..t, potR 0 τ = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun τ hτ ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge ht] at hτ; exact potR_zero_of_notMem (Or.inl hτ.2)

private lemma resStageVec_of_stageTime_succ_le (k : ℕ) {t : ℝ} (ht : stageTime (k + 1) ≤ t) :
    resStageVec k t = ![-(1 / Real.sqrt 2), 0, 0] := by
  have hi : ∀ u v, IntervalIntegrable (potR k) volume u v :=
    fun u v ↦ (continuous_potR k).intervalIntegrable u v
  have h0 : (∫ τ in (stageTime (k + 1))..t, potR k τ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun τ hτ ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht] at hτ; exact potR_eq_zero_of_stageTime_succ_le hτ.1
  have hint : (∫ τ in (midTime2 k)..t, potR k τ) = Real.pi / Real.sqrt 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi (midTime2 k) (stageTime (k + 1))) (hi (stageTime (k + 1)) t),
      integral_potR_substep3 k, h0, add_zero]
  have h1 : ¬ t ≤ midTime1 k := not_le.mpr
    (((midTime1_lt_midTime2 k).trans (midTime2_lt_stageTime_succ k)).trans_le ht)
  have h2 : ¬ t ≤ midTime2 k := not_le.mpr ((midTime2_lt_stageTime_succ k).trans_le ht)
  rw [resStageVec_def, ite_eq_right h1, ite_eq_right h2, hint, transferExpMat_move3_scaled]

private lemma drop_prefix_not_le {m : ℕ} {t : ℝ} (ht : stageTime (m + 1) < t) :
    ¬ t ≤ midTime1 m ∧ ¬ t ≤ midTime2 m ∧ ¬ t ≤ stageTime (m + 1) :=
  ⟨not_le.mpr (((midTime1_lt_midTime2 m).trans (midTime2_lt_stageTime_succ m)).trans ht),
   not_le.mpr ((midTime2_lt_stageTime_succ m).trans ht), not_le.mpr ht⟩

private lemma resP_eq_stageVec1_of_stageTime_lt (k : ℕ) {t : ℝ} (ht : stageTime k < t) :
    resP k t = resStageVec k t 1 := by
  match k with
  | 0 => rfl
  | 1 => rw [resP_one_def, ite_eq_right (not_le.mpr ht)]
  | m + 2 =>
    obtain ⟨h1, h2, h3⟩ :=
      drop_prefix_not_le ((stageTime_strictMono (Nat.lt_succ_self (m + 1))).trans ht)
    rw [resP_add_two_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
      ite_eq_right (not_le.mpr ht)]

private lemma resS_eq_stageVec2_of_stageTime_lt (k : ℕ) {t : ℝ} (ht : stageTime k < t) :
    resS k t = resStageVec k t 2 := by
  cases k with
  | zero => rfl
  | succ m =>
    obtain ⟨h1, h2, h3⟩ := drop_prefix_not_le ht
    rw [resS_succ_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma res_eq_stageVec_of_mem_Ioc (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioc (stageTime n) (stageTime (n + 1))) :
    ![resP (n + 1) t, resP n t, resS n t] = resStageVec n t := by
  have hp1 : resP (n + 1) t = resStageVec n t 0 := by
    cases n with
    | zero => rw [resP_one_def, ite_eq_left ht.2]
    | succ m =>
      obtain ⟨h1, h2, h3⟩ := drop_prefix_not_le ht.1
      rw [resP_add_two_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left ht.2]
  ext i; fin_cases i
  · exact hp1
  · exact resP_eq_stageVec1_of_stageTime_lt n ht.1
  · exact resS_eq_stageVec2_of_stageTime_lt n ht.1

/-- Every `resS k` vanishes on `[stageTime (k + 1), ∞)`. -/
theorem resS_eq_zero_of_stageTime_succ_le (k : ℕ) {t : ℝ} (ht : stageTime (k + 1) ≤ t) :
    resS k t = 0 := by
  rw [resS_eq_stageVec2_of_stageTime_lt k ((stageTime_strictMono (Nat.lt_succ_self k)).trans_le ht),
    resStageVec_of_stageTime_succ_le k ht]; rfl

/-- Every `resP k` vanishes on `[stageTime (k + 1), ∞)`. -/
theorem resP_eq_zero_of_stageTime_succ_le (k : ℕ) {t : ℝ} (ht : stageTime (k + 1) ≤ t) :
    resP k t = 0 := by
  rw [resP_eq_stageVec1_of_stageTime_lt k ((stageTime_strictMono (Nat.lt_succ_self k)).trans_le ht),
    resStageVec_of_stageTime_succ_le k ht]; rfl

private lemma res_nonpos {t : ℝ} (ht : t ≤ 0) :
    ![resP 1 t, resP 0 t, resS 0 t] = move1Init := by
  have hst1 : t ≤ stageTime 1 := ht.trans (stageTime_nonneg 1)
  have h1 : t ≤ midTime1 0 := ht.trans ((stageTime_nonneg 0).trans (stageTime_lt_midTime1 0).le)
  have hvec : resStageVec 0 t = move1Init := by
    rw [resStageVec_def, ite_eq_left h1, show stageTime 0 = 0 from rfl,
      integral_potR_zero_of_nonpos ht, transferExpMat_zero, Matrix.one_mulVec]
  ext i; fin_cases i
  · change resP 1 t = move1Init 0; rw [resP_one_def, ite_eq_left hst1, hvec]
  · change resP 0 t = move1Init 1; rw [resP_zero_def, hvec]
  · change resS 0 t = move1Init 2; rw [resS_zero_def, hvec]

private lemma resP_eq_zero_of_nonpos {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ≤ 0) : resP k t = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [resP_add_two_def,
    ite_eq_left (ht.trans ((stageTime_nonneg n).trans (stageTime_lt_midTime1 n).le))]

private lemma resS_eq_zero_of_nonpos {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≤ 0) : resS k t = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [resS_succ_def,
    ite_eq_left (ht.trans ((stageTime_nonneg n).trans (stageTime_lt_midTime1 n).le))]

/-- Support localization of `resP` on Stage `n` (`[stageTime n, stageTime (n + 1)]`):
`resP k t = 0` whenever `k < n` or `n + 2 < k`. -/
theorem resP_eq_zero_of_stage (n : ℕ) {k : ℕ} (hk : k < n ∨ n + 2 < k) {t : ℝ}
    (ht : t ∈ Icc (stageTime n) (stageTime (n + 1))) : resP k t = 0 := by
  rcases hk with hlt | hgt
  · exact resP_eq_zero_of_stageTime_succ_le k
      ((stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)).trans ht.1)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [resP_add_two_def, ite_eq_left (ht.2.trans
      ((stageTime_strictMono.monotone (by omega : n + 1 ≤ m)).trans (stageTime_lt_midTime1 m).le))]

/-- Support localization of `resS` on Stage `n` (`[stageTime n, stageTime (n + 1)]`):
`resS k t = 0` whenever `k < n` or `n + 1 < k`. -/
theorem resS_eq_zero_of_stage (n : ℕ) {k : ℕ} (hk : k < n ∨ n + 1 < k) {t : ℝ}
    (ht : t ∈ Icc (stageTime n) (stageTime (n + 1))) : resS k t = 0 := by
  rcases hk with hlt | hgt
  · exact resS_eq_zero_of_stageTime_succ_le k
      ((stageTime_strictMono.monotone (Nat.succ_le_of_lt hlt)).trans ht.1)
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [resS_succ_def, ite_eq_left (ht.2.trans
      ((stageTime_strictMono.monotone (by omega : n + 1 ≤ m)).trans (stageTime_lt_midTime1 m).le))]

/-- Stage `n`, Substep 1 (`t ∈ [stageTime n, midTime1 n]`): the active triplet
`(resP (n + 1), resP n, resS n)` follows Move 1 driven by `potR n`. -/
theorem res_substep1 (n : ℕ) {t : ℝ} (ht : t ∈ Icc (stageTime n) (midTime1 n)) :
    ![resP (n + 1) t, resP n t, resS n t] =
      (transferExpMat (∫ τ in (stageTime n)..t, potR n τ)).mulVec move1Init := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp only [intervalIntegral.integral_same, transferExpMat_zero, Matrix.one_mulVec]
    cases n with
    | zero => exact res_nonpos (by simp)
    | succ m =>
      have h1 : ¬ stageTime (m + 1) ≤ midTime1 m :=
        not_le.mpr ((midTime1_lt_midTime2 m).trans (midTime2_lt_stageTime_succ m))
      have h2 : ¬ stageTime (m + 1) ≤ midTime2 m := not_le.mpr (midTime2_lt_stageTime_succ m)
      ext i; fin_cases i
      · change resP (m + 2) (stageTime (m + 1)) = move1Init 0
        rw [resP_add_two_def, ite_eq_right h1, ite_eq_right h2, ite_eq_left le_rfl, move1Init_apply]
        rfl
      · change resP (m + 1) (stageTime (m + 1)) = move1Init 1
        have hv := congrFun
          (res_eq_stageVec_of_mem_Ioc m ⟨stageTime_strictMono (Nat.lt_succ_self m), le_rfl⟩) 0
        change resP (m + 1) (stageTime (m + 1)) = resStageVec m (stageTime (m + 1)) 0 at hv
        rw [hv, resStageVec_of_stageTime_succ_le m le_rfl, move1Init_apply]; rfl
      · change resS (m + 1) (stageTime (m + 1)) = move1Init 2
        rw [resS_succ_def, ite_eq_right h1, ite_eq_right h2, ite_eq_left le_rfl, move1Init_apply]
        rfl
  · rw [res_eq_stageVec_of_mem_Ioc n
      ⟨hgt, ht.2.trans ((midTime1_lt_midTime2 n).trans (midTime2_lt_stageTime_succ n)).le⟩,
      resStageVec_def, ite_eq_left ht.2]

private lemma resP_eq_zero_on_substep1 (n : ℕ) {k : ℕ} (hk0 : k ≠ n) (hk1 : k ≠ n + 1) {t : ℝ}
    (ht : t ∈ Icc (stageTime n) (midTime1 n)) : resP k t = 0 := by
  by_cases hk2 : k = n + 2
  · subst hk2; rw [resP_add_two_def, ite_eq_left ht.2]
  · exact resP_eq_zero_of_stage n (by omega)
      ⟨ht.1, ht.2.trans ((midTime1_lt_midTime2 n).trans (midTime2_lt_stageTime_succ n)).le⟩

private lemma resS_eq_zero_on_substep1 (n : ℕ) {k : ℕ} (hk : k ≠ n) {t : ℝ}
    (ht : t ∈ Icc (stageTime n) (midTime1 n)) : resS k t = 0 := by
  by_cases hk1 : k = n + 1
  · subst hk1; rw [resS_succ_def, ite_eq_left ht.2]
  · exact resS_eq_zero_of_stage n (by omega)
      ⟨ht.1, ht.2.trans ((midTime1_lt_midTime2 n).trans (midTime2_lt_stageTime_succ n)).le⟩

/-- Stage `n`, Substep 2 (`t ∈ [midTime1 n, midTime2 n]`): the active triplet
`(resP (n + 2), resP (n + 1), resS (n + 1))` follows scaled Move 2 driven by `potR (n + 1)`. -/
theorem res_substep2 (n : ℕ) {t : ℝ} (ht : t ∈ Icc (midTime1 n) (midTime2 n)) :
    ![resP (n + 2) t, resP (n + 1) t, resS (n + 1) t] =
      (transferExpMat (∫ τ in (midTime1 n)..t, potR (n + 1) τ)).mulVec
        ![0, 1 / Real.sqrt 2, 0] := by
  have hmem : t ∈ Ioc (stageTime n) (stageTime (n + 1)) :=
    ⟨(stageTime_lt_midTime1 n).trans_le ht.1, ht.2.trans (midTime2_lt_stageTime_succ n).le⟩
  have hp1 : resP (n + 1) t = resStageVec n t 0 := congrFun (res_eq_stageVec_of_mem_Ioc n hmem) 0
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp only [intervalIntegral.integral_same, transferExpMat_zero, Matrix.one_mulVec]
    ext i; fin_cases i
    · change resP (n + 2) (midTime1 n) = 0; rw [resP_add_two_def, ite_eq_left le_rfl]
    · change resP (n + 1) (midTime1 n) = 1 / Real.sqrt 2
      rw [hp1, resStageVec_def, ite_eq_left le_rfl, integral_potR_substep1 n, transferExpMat_move1,
        move1Target_apply]; rfl
    · change resS (n + 1) (midTime1 n) = 0; rw [resS_succ_def, ite_eq_left le_rfl]
  · have hnot1 : ¬ t ≤ midTime1 n := not_le.mpr hgt
    ext i; fin_cases i
    · change resP (n + 2) t = _; rw [resP_add_two_def, ite_eq_right hnot1, ite_eq_left ht.2]; rfl
    · change resP (n + 1) t = _; rw [hp1, resStageVec_def, ite_eq_right hnot1, ite_eq_left ht.2]
      rfl
    · change resS (n + 1) t = _; rw [resS_succ_def, ite_eq_right hnot1, ite_eq_left ht.2]; rfl

private lemma resS_eq_on_substep2 (n : ℕ) {t : ℝ} (ht : t ∈ Icc (midTime1 n) (midTime2 n)) :
    resS n t = 1 / Real.sqrt 2 := by
  rw [resS_eq_stageVec2_of_stageTime_lt n ((stageTime_lt_midTime1 n).trans_le ht.1),
    resStageVec_def]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_left le_rfl, integral_potR_substep1 n, transferExpMat_move1, move1Target_apply]; rfl
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left ht.2]; rfl

private lemma resP_eq_zero_on_substep2 (n : ℕ) {k : ℕ} (hk1 : k ≠ n + 1) (hk2 : k ≠ n + 2) {t : ℝ}
    (ht : t ∈ Icc (midTime1 n) (midTime2 n)) : resP k t = 0 := by
  by_cases hkn : k = n
  · subst hkn
    rw [resP_eq_stageVec1_of_stageTime_lt k ((stageTime_lt_midTime1 k).trans_le ht.1),
      resStageVec_def]
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [ite_eq_left le_rfl, integral_potR_substep1 k, transferExpMat_move1, move1Target_apply]
      rfl
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left ht.2]; rfl
  · exact resP_eq_zero_of_stage n (by omega)
      ⟨(stageTime_lt_midTime1 n).le.trans ht.1, ht.2.trans (midTime2_lt_stageTime_succ n).le⟩

private lemma resS_eq_zero_on_substep2 (n : ℕ) {k : ℕ} (hk0 : k ≠ n) (hk1 : k ≠ n + 1) {t : ℝ}
    (ht : t ∈ Icc (midTime1 n) (midTime2 n)) : resS k t = 0 :=
  resS_eq_zero_of_stage n (by omega)
    ⟨(stageTime_lt_midTime1 n).le.trans ht.1, ht.2.trans (midTime2_lt_stageTime_succ n).le⟩

/-- Stage `n`, Substep 3 (`t ∈ [midTime2 n, stageTime (n + 1)]`): the active triplet
`(resP (n + 1), resP n, resS n)` follows scaled Move 3 driven by `potR n`. -/
theorem res_substep3 (n : ℕ) {t : ℝ} (ht : t ∈ Icc (midTime2 n) (stageTime (n + 1))) :
    ![resP (n + 1) t, resP n t, resS n t] =
      (transferExpMat (∫ τ in (midTime2 n)..t, potR n τ)).mulVec ![0, 0, 1 / Real.sqrt 2] := by
  have hnot1 : ¬ t ≤ midTime1 n := not_le.mpr ((midTime1_lt_midTime2 n).trans_le ht.1)
  rw [res_eq_stageVec_of_mem_Ioc n
    ⟨((stageTime_lt_midTime1 n).trans (midTime1_lt_midTime2 n)).trans_le ht.1, ht.2⟩,
    resStageVec_def, ite_eq_right hnot1]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_left le_rfl, intervalIntegral.integral_same, transferExpMat_zero,
      Matrix.one_mulVec, integral_potR_succ_substep2 n, transferExpMat_move2_scaled]; rfl
  · rw [ite_eq_right (not_le.mpr hgt)]

private lemma resP_add_two_eq_on_substep3 (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (midTime2 n) (stageTime (n + 1))) : resP (n + 2) t = 1 / 2 := by
  rw [resP_add_two_def, ite_eq_right (not_le.mpr ((midTime1_lt_midTime2 n).trans_le ht.1))]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_left le_rfl, integral_potR_succ_substep2 n, transferExpMat_move2_scaled]; rfl
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left ht.2]

private lemma resS_succ_eq_on_substep3 (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (midTime2 n) (stageTime (n + 1))) : resS (n + 1) t = 1 / 2 := by
  rw [resS_succ_def, ite_eq_right (not_le.mpr ((midTime1_lt_midTime2 n).trans_le ht.1))]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · rw [ite_eq_left le_rfl, integral_potR_succ_substep2 n, transferExpMat_move2_scaled]; rfl
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left ht.2]

/-- Checkpoint identity at `stageTime n`:
`![resP (n + 1) (stageTime n), resP n (stageTime n), resS n (stageTime n)] = move1Init`. -/
theorem res_stageTime (n : ℕ) :
    ![resP (n + 1) (stageTime n), resP n (stageTime n), resS n (stageTime n)] =
      ![1 / 2, -(1 / Real.sqrt 2), 1 / 2] := by
  simpa [move1Init_def] using res_substep1 n ⟨le_rfl, (stageTime_lt_midTime1 n).le⟩

/-- Checkpoint identity at `midTime1 n`:
`![resP (n + 1) (midTime1 n), resP n (midTime1 n), resS n (midTime1 n)] = move1Target`. -/
theorem res_midTime1 (n : ℕ) :
    ![resP (n + 1) (midTime1 n), resP n (midTime1 n), resS n (midTime1 n)] =
      ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] := by
  have h := res_substep1 n ⟨(stageTime_lt_midTime1 n).le, le_rfl⟩
  rwa [integral_potR_substep1 n, transferExpMat_move1, move1Target_def] at h

/-- Checkpoint identities at `midTime2 n`. -/
theorem res_midTime2 (n : ℕ) :
    ![resP (n + 2) (midTime2 n), resP (n + 1) (midTime2 n), resS (n + 1) (midTime2 n)] =
        ![1 / 2, 0, 1 / 2] ∧
      resP n (midTime2 n) = 0 ∧ resS n (midTime2 n) = 1 / Real.sqrt 2 := by
  have hmem : midTime2 n ∈ Icc (midTime1 n) (midTime2 n) := ⟨(midTime1_lt_midTime2 n).le, le_rfl⟩
  have h2 := res_substep2 n hmem
  rw [integral_potR_succ_substep2 n, transferExpMat_move2_scaled] at h2
  exact ⟨h2, resP_eq_zero_on_substep2 n (by omega) (by omega) hmem, resS_eq_on_substep2 n hmem⟩

private lemma sum_sq_fin3 (a b c : ℝ) :
    ∑ i : Fin 3, (![a, b, c] : Fin 3 → ℝ) i ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [Fin.sum_univ_three]; rfl

private lemma sq_inv_sqrt_two : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma sum_sq_move1Init : ∑ i : Fin 3, move1Init i ^ 2 = 1 := by
  rw [move1Init_def, sum_sq_fin3]; linarith [sq_inv_sqrt_two]

private lemma sum_sq_move2Scaled :
    ∑ i : Fin 3, (![0, 1 / Real.sqrt 2, 0] : Fin 3 → ℝ) i ^ 2 = 1 / 2 := by
  rw [sum_sq_fin3]; linarith [sq_inv_sqrt_two]

private lemma sum_sq_move3Scaled :
    ∑ i : Fin 3, (![0, 0, 1 / Real.sqrt 2] : Fin 3 → ℝ) i ^ 2 = 1 / 2 := by
  rw [sum_sq_fin3]; linarith [sq_inv_sqrt_two]

private lemma inv_sqrt_two_le_one : |1 / Real.sqrt 2| ≤ 1 :=
  (abs_of_nonneg (by positivity)).trans_le
    (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (by positivity))

private lemma abs_resStageVec_le_one (m : ℕ) (t : ℝ) (i : Fin 3) : |resStageVec m t i| ≤ 1 := by
  rw [resStageVec_def]; split_ifs
  · exact abs_transferExpMat_mulVec_le_one _ sum_sq_move1Init.le i
  · fin_cases i
    · exact abs_transferExpMat_mulVec_le_one _ (sum_sq_move2Scaled.trans_le (by norm_num)) 1
    · simp
    · exact inv_sqrt_two_le_one
  · exact abs_transferExpMat_mulVec_le_one _ (sum_sq_move3Scaled.trans_le (by norm_num)) i

/-- Uniform amplitude bound `|resS k t| ≤ 1`. -/
theorem abs_resS_le_one (k : ℕ) (t : ℝ) : |resS k t| ≤ 1 := by
  cases k with
  | zero => exact abs_resStageVec_le_one 0 t 2
  | succ n =>
    rw [resS_succ_def]; split_ifs
    · simp
    · exact abs_transferExpMat_mulVec_le_one _ (sum_sq_move2Scaled.trans_le (by norm_num)) 2
    · norm_num
    · exact abs_resStageVec_le_one (n + 1) t 2

/-- Uniform amplitude bound `|resP k t| ≤ 1`. -/
theorem abs_resP_le_one (k : ℕ) (t : ℝ) : |resP k t| ≤ 1 := by
  match k with
  | 0 => exact abs_resStageVec_le_one 0 t 1
  | 1 => rw [resP_one_def]; split_ifs <;> [exact abs_resStageVec_le_one 0 t 0;
      exact abs_resStageVec_le_one 1 t 1]
  | n + 2 =>
    rw [resP_add_two_def]; split_ifs
    · simp
    · exact abs_transferExpMat_mulVec_le_one _ (sum_sq_move2Scaled.trans_le (by norm_num)) 0
    · norm_num
    · exact abs_resStageVec_le_one (n + 1) t 0
    · exact abs_resStageVec_le_one (n + 2) t 1

/-- Stage `n` $\ell^2$ energy conservation identity: on `[stageTime n, stageTime (n + 1)]`,
`(resP n t) ^ 2 + (resS n t) ^ 2 + (resP (n + 1) t) ^ 2 + (resS (n + 1) t) ^ 2 +
  (resP (n + 2) t) ^ 2 = 1`. -/
theorem sum_sq_res_stage (n : ℕ) {t : ℝ} (ht : t ∈ Icc (stageTime n) (stageTime (n + 1))) :
    (resP n t) ^ 2 + (resS n t) ^ 2 + (resP (n + 1) t) ^ 2 + (resS (n + 1) t) ^ 2 +
      (resP (n + 2) t) ^ 2 = 1 := by
  by_cases h1 : t ≤ midTime1 n
  · have hmem : t ∈ Icc (stageTime n) (midTime1 n) := ⟨ht.1, h1⟩
    have hsum := sum_sq_transferExpMat_mulVec (∫ τ in (stageTime n)..t, potR n τ) move1Init
    rw [← res_substep1 n hmem, sum_sq_fin3, sum_sq_move1Init] at hsum
    rw [resP_eq_zero_on_substep1 n (k := n + 2) (by omega) (by omega) hmem,
      resS_eq_zero_on_substep1 n (k := n + 1) (by omega) hmem]; linarith
  · by_cases h2 : t ≤ midTime2 n
    · have hmem : t ∈ Icc (midTime1 n) (midTime2 n) := ⟨le_of_not_ge h1, h2⟩
      have hsum := sum_sq_transferExpMat_mulVec
        (∫ τ in (midTime1 n)..t, potR (n + 1) τ) ![0, 1 / Real.sqrt 2, 0]
      rw [← res_substep2 n hmem, sum_sq_fin3, sum_sq_move2Scaled] at hsum
      rw [resP_eq_zero_on_substep2 n (k := n) (by omega) (by omega) hmem,
        resS_eq_on_substep2 n hmem, sq_inv_sqrt_two]; linarith
    · have hmem : t ∈ Icc (midTime2 n) (stageTime (n + 1)) := ⟨le_of_not_ge h2, ht.2⟩
      have hsum := sum_sq_transferExpMat_mulVec
        (∫ τ in (midTime2 n)..t, potR n τ) ![0, 0, 1 / Real.sqrt 2]
      rw [← res_substep3 n hmem, sum_sq_fin3, sum_sq_move3Scaled] at hsum
      rw [resP_add_two_eq_on_substep3 n hmem, resS_succ_eq_on_substep3 n hmem]; linarith

private lemma sum_sq_res_nonpos {t : ℝ} (ht : t ≤ 0) :
    (resP 0 t) ^ 2 + (resS 0 t) ^ 2 + (resP 1 t) ^ 2 + (resS 1 t) ^ 2 + (resP 2 t) ^ 2 = 1 := by
  have hsum := sum_sq_move1Init
  rw [← res_nonpos ht, sum_sq_fin3] at hsum
  rw [resP_eq_zero_of_nonpos (le_refl 2) ht, resS_eq_zero_of_nonpos (le_refl 1) ht]; linarith

private def chainRhsP (k : ℕ) (t : ℝ) : ℝ :=
  (if k = 0 then 0 else resP (k - 1) t * potR (k - 1) t) -
    resP (k + 1) t * potR k t - resS k t * potR k t

private abbrev ChainDerivWithin (I : Set ℝ) (t : ℝ) : Prop :=
  (∀ k : ℕ, HasDerivWithinAt (resP k) (chainRhsP k t) I t) ∧
    (∀ k : ℕ, HasDerivWithinAt (resS k) (resP k t * potR k t) I t)

private lemma hasDerivWithinAt_chain_of_propagator {I : Set ℝ} {m : ℕ} {a : ℝ} {v₀ : Fin 3 → ℝ}
    (hpot : ∀ t ∈ I, ∀ j ≠ m, potR j t = 0)
    (hprop : ∀ u ∈ I, ![resP (m + 1) u, resP m u, resS m u] =
      (transferExpMat (∫ τ in a..u, potR m τ)).mulVec v₀)
    (hconstP : ∀ k, k ≠ m → k ≠ m + 1 → ∃ c : ℝ, ∀ u ∈ I, resP k u = c)
    (hconstS : ∀ k, k ≠ m → ∃ c : ℝ, ∀ u ∈ I, resS k u = c) :
    ∀ t ∈ I, ChainDerivWithin I t := by
  intro t ht
  let Y : ℝ → Fin 3 → ℝ := fun u ↦ (transferExpMat (∫ τ in a..u, potR m τ)).mulVec v₀
  have hY : HasDerivWithinAt Y (potR m t • transferMat.mulVec (Y t)) I t :=
    (hasDerivAt_transferExpMat_integral (continuous_potR m) a v₀ t).hasDerivWithinAt
  have hY0 : ∀ u ∈ I, resP (m + 1) u = Y u 0 := fun u hu ↦ by simpa using congrFun (hprop u hu) 0
  have hY1 : ∀ u ∈ I, resP m u = Y u 1 := fun u hu ↦ by simpa using congrFun (hprop u hu) 1
  have hY2 : ∀ u ∈ I, resS m u = Y u 2 := fun u hu ↦ by simpa using congrFun (hprop u hu) 2
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · by_cases hkm : k = m
    · subst hkm; convert (hasDerivWithinAt_pi.mp hY 1).congr hY1 (hY1 t ht) using 1
      simp only [chainRhsP, Pi.smul_apply, smul_eq_mul, transferMat_mulVec_1,
        ← hY0 t ht, ← hY2 t ht]
      have hfirst : (if k = 0 then 0 else resP (k - 1) t * potR (k - 1) t) = 0 := by
        split_ifs <;> [rfl; rw [hpot t ht (k - 1) (by omega), mul_zero]]
      rw [hfirst]; ring
    · by_cases hkm1 : k = m + 1
      · subst hkm1; convert (hasDerivWithinAt_pi.mp hY 0).congr hY0 (hY0 t ht) using 1
        simp only [chainRhsP, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, transferMat_mulVec_0, ← hY1 t ht,
          hpot t ht (m + 1) (by omega), mul_zero, sub_zero]; ring
      · obtain ⟨c, hc⟩ := hconstP k hkm hkm1
        convert (hasDerivWithinAt_const t I c).congr hc (hc t ht) using 1
        simp only [chainRhsP, hpot t ht k hkm, mul_zero, sub_zero]
        split_ifs <;> [rfl; rw [hpot t ht (k - 1) (by omega), mul_zero]]
  · by_cases hkm : k = m
    · subst hkm; convert (hasDerivWithinAt_pi.mp hY 2).congr hY2 (hY2 t ht) using 1
      simp only [Pi.smul_apply, smul_eq_mul, transferMat_mulVec_2, ← hY1 t ht]; ring
    · obtain ⟨c, hc⟩ := hconstS k hkm
      convert (hasDerivWithinAt_const t I c).congr hc (hc t ht) using 1
      simp [hpot t ht k hkm]

private lemma hasDerivAt_chain (t : ℝ) :
    (∀ k : ℕ, HasDerivAt (resP k) (chainRhsP k t) t) ∧
      (∀ k : ℕ, HasDerivAt (resS k) (resP k t * potR k t) t) := by
  have hs1 (n : ℕ) := hasDerivWithinAt_chain_of_propagator (I := Icc (stageTime n) (midTime1 n))
    (m := n) (a := stageTime n) (v₀ := move1Init)
    (fun _ ht _ hj ↦ potR_eq_zero_on_substep1 hj ht) (fun _ ↦ res_substep1 n)
    (fun _ hk0 hk1 ↦ ⟨0, fun _ ↦ resP_eq_zero_on_substep1 n hk0 hk1⟩)
    (fun _ hk0 ↦ ⟨0, fun _ ↦ resS_eq_zero_on_substep1 n hk0⟩)
  have hs2 (n : ℕ) := hasDerivWithinAt_chain_of_propagator (I := Icc (midTime1 n) (midTime2 n))
    (m := n + 1) (a := midTime1 n) (v₀ := ![0, 1 / Real.sqrt 2, 0])
    (fun _ ht _ hj ↦ potR_eq_zero_on_substep2 hj ht) (fun _ ↦ res_substep2 n)
    (fun _ hk1 hk2 ↦ ⟨0, fun _ ↦ resP_eq_zero_on_substep2 n hk1 hk2⟩)
    (fun k hk1 ↦ if hkn : k = n then ⟨1 / Real.sqrt 2, fun _ hu ↦ hkn ▸ resS_eq_on_substep2 n hu⟩
      else ⟨0, fun _ ↦ resS_eq_zero_on_substep2 n hkn hk1⟩)
  have hs3 (n : ℕ) := hasDerivWithinAt_chain_of_propagator
    (I := Icc (midTime2 n) (stageTime (n + 1))) (m := n) (a := midTime2 n)
    (v₀ := ![0, 0, 1 / Real.sqrt 2])
    (fun _ ht _ hj ↦ potR_eq_zero_on_substep3 hj ht) (fun _ ↦ res_substep3 n)
    (fun k hk0 hk1 ↦ if hk2 : k = n + 2 then
        ⟨1 / 2, fun _ hu ↦ hk2 ▸ resP_add_two_eq_on_substep3 n hu⟩
      else ⟨0, fun _ hu ↦ resP_eq_zero_of_stage n (by omega)
        ⟨((stageTime_lt_midTime1 n).trans (midTime1_lt_midTime2 n)).le.trans hu.1, hu.2⟩⟩)
    (fun k hk0 ↦ if hk1 : k = n + 1 then ⟨1 / 2, fun _ hu ↦ hk1 ▸ resS_succ_eq_on_substep3 n hu⟩
      else ⟨0, fun _ hu ↦ resS_eq_zero_of_stage n (by omega)
        ⟨((stageTime_lt_midTime1 n).trans (midTime1_lt_midTime2 n)).le.trans hu.1, hu.2⟩⟩)
  have hint {I : Set ℝ} {x : ℝ} (hI : I ∈ 𝓝 x) (h : ChainDerivWithin I x) :
      (∀ k, HasDerivAt (resP k) (chainRhsP k x) x) ∧
        (∀ k, HasDerivAt (resS k) (resP k x * potR k x) x) :=
    ⟨fun k ↦ (h.1 k).hasDerivAt hI, fun k ↦ (h.2 k).hasDerivAt hI⟩
  have hglue {a c b : ℝ} (hac : a < c) (hcb : c < b)
      (hl : ChainDerivWithin (Icc a c) c) (hr : ChainDerivWithin (Icc c b) c) :=
    hint (Icc_mem_nhds hac hcb)
      ⟨fun k ↦ (Icc_union_Icc_eq_Icc hac.le hcb.le) ▸ (hl.1 k).union (hr.1 k),
       fun k ↦ (Icc_union_Icc_eq_Icc hac.le hcb.le) ▸ (hl.2 k).union (hr.2 k)⟩
  by_cases ht0 : t < midTime1 0
  · refine hint (Iic_mem_nhds ht0) (hasDerivWithinAt_chain_of_propagator (m := 0) (a := 0)
      (v₀ := move1Init) (fun u hu j hj ↦ ?_) (fun u hu ↦ ?_)
      (fun k hk0 hk1 ↦ ⟨0, fun u hu ↦ ?_⟩) (fun k hk0 ↦ ⟨0, fun u hu ↦ ?_⟩) t ht0.le)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine potR_succ_of_notMem i (Or.inl (hu.trans ?_))
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hpos
      · exact le_rfl
      · exact ((midTime1_lt_midTime2 0).trans (midTime2_lt_stageTime_succ 0)).le.trans
          ((stageTime_strictMono.monotone (Nat.succ_le_of_lt hpos)).trans
            (stageTime_lt_midTime1 i).le)
    · by_cases hu0 : 0 ≤ u
      · simpa using res_substep1 0 ⟨hu0, hu⟩
      · rw [res_nonpos (le_of_not_ge hu0), integral_potR_zero_of_nonpos (le_of_not_ge hu0),
          transferExpMat_zero, Matrix.one_mulVec]
    · exact if hu0 : 0 ≤ u then resP_eq_zero_on_substep1 0 hk0 hk1 ⟨hu0, hu⟩
        else resP_eq_zero_of_nonpos (by omega) (le_of_not_ge hu0)
    · exact if hu0 : 0 ≤ u then resS_eq_zero_on_substep1 0 hk0 ⟨hu0, hu⟩
        else resS_eq_zero_of_nonpos (by omega) (le_of_not_ge hu0)
  · have ⟨hlo, hhi⟩ := stageTime_stageIdx_mem
      ((stageTime_nonneg 0).trans ((stageTime_lt_midTime1 0).le.trans (not_lt.mp ht0)))
    generalize stageIdx t = n at hlo hhi
    rcases eq_or_lt_of_le hlo with heq_st | hgt_st
    · cases n with
      | zero => exact (ht0 (heq_st ▸ stageTime_lt_midTime1 0)).elim
      | succ m =>
        subst heq_st; exact hglue (midTime2_lt_stageTime_succ m) (stageTime_lt_midTime1 (m + 1))
          (hs3 m _ ⟨(midTime2_lt_stageTime_succ m).le, le_rfl⟩)
          (hs1 (m + 1) _ ⟨le_rfl, (stageTime_lt_midTime1 (m + 1)).le⟩)
    · by_cases hm1 : t < midTime1 n
      · exact hint (Icc_mem_nhds hgt_st hm1) (hs1 n t ⟨hgt_st.le, hm1.le⟩)
      · rcases eq_or_lt_of_le (not_lt.mp hm1) with rfl | hgt1
        · exact hglue (stageTime_lt_midTime1 n) (midTime1_lt_midTime2 n)
            (hs1 n _ ⟨(stageTime_lt_midTime1 n).le, le_rfl⟩)
            (hs2 n _ ⟨le_rfl, (midTime1_lt_midTime2 n).le⟩)
        · by_cases hm2 : t < midTime2 n
          · exact hint (Icc_mem_nhds hgt1 hm2) (hs2 n t ⟨hgt1.le, hm2.le⟩)
          · rcases eq_or_lt_of_le (not_lt.mp hm2) with rfl | hgt2
            · exact hglue (midTime1_lt_midTime2 n) (midTime2_lt_stageTime_succ n)
                (hs2 n _ ⟨(midTime1_lt_midTime2 n).le, le_rfl⟩)
                (hs3 n _ ⟨le_rfl, (midTime2_lt_stageTime_succ n).le⟩)
            · exact hint (Icc_mem_nhds hgt2 hhi) (hs3 n t ⟨hgt2.le, hhi.le⟩)

/-- Global reduced chain ODE for `resP k`. -/
theorem hasDerivAt_resP (k : ℕ) (t : ℝ) :
    HasDerivAt (resP k)
      ((if k = 0 then 0 else resP (k - 1) t * potR (k - 1) t) -
        resP (k + 1) t * potR k t - resS k t * potR k t) t :=
  (hasDerivAt_chain t).1 k

/-- Global reduced chain ODE for `resS k`. -/
theorem hasDerivAt_resS (k : ℕ) (t : ℝ) :
    HasDerivAt (resS k) (resP k t * potR k t) t :=
  (hasDerivAt_chain t).2 k

private lemma contDiff_nat_resP_resS (m : ℕ) :
    ∀ k : ℕ, ContDiff ℝ m (resP k) ∧ ContDiff ℝ m (resS k) := by
  induction m with
  | zero =>
    exact fun k ↦ ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_resP k t).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_resS k t).continuousAt)⟩
  | succ m ih =>
    intro k
    have hc_first : ContDiff ℝ m
        (fun t ↦ if k = 0 then (0 : ℝ) else resP (k - 1) t * potR (k - 1) t) := by
      split_ifs <;> [exact contDiff_const; exact (ih (k - 1)).1.mul (contDiff_potR (k - 1))]
    refine ⟨(contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
        ⟨fun t ↦ (hasDerivAt_resP k t).differentiableAt, by simp, ?_⟩,
      (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
        ⟨fun t ↦ (hasDerivAt_resS k t).differentiableAt, by simp, ?_⟩⟩
    · rw [funext fun t ↦ (hasDerivAt_resP k t).deriv]
      exact (hc_first.sub ((ih (k + 1)).1.mul (contDiff_potR k))).sub
        ((ih k).2.mul (contDiff_potR k))
    · rw [funext fun t ↦ (hasDerivAt_resS k t).deriv]; exact (ih k).1.mul (contDiff_potR k)

/-- Global $C^\infty$ smoothness of `resP k`. -/
@[fun_prop]
theorem contDiff_resP (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (resP k) :=
  (contDiff_all_iff_nat.mpr fun m ↦ (contDiff_nat_resP_resS m k).1) n

/-- Global $C^\infty$ smoothness of `resS k`. -/
@[fun_prop]
theorem contDiff_resS (k : ℕ) {n : ℕ∞} : ContDiff ℝ n (resS k) :=
  (contDiff_all_iff_nat.mpr fun m ↦ (contDiff_nat_resP_resS m k).2) n

/-- Continuity of `resP k`. -/
@[fun_prop]
theorem continuous_resP (k : ℕ) : Continuous (resP k) := (contDiff_resP k (n := 0)).continuous

/-- Continuity of `resS k`. -/
@[fun_prop]
theorem continuous_resS (k : ℕ) : Continuous (resS k) := (contDiff_resS k (n := 0)).continuous

/-! ### 2. Lattice Resonant Solution `resA` -/

/-- Lattice $(\mathcal{RFS})$ solution `resA m t` ($a_m(t)$). -/
def resA (m : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  @dite _ (∃ k : ℕ, m = resM k) (Classical.propDecidable _) (fun h ↦ (resP (Nat.find h) t : ℂ))
    fun _ ↦ @dite _ (∃ k : ℕ, m = resM k - resL k) (Classical.propDecidable _)
      (fun h ↦ (resS (Nat.find h) t : ℂ)) fun _ ↦ 0

/-- Definitional expansion of `resA`. -/
theorem resA_def (m : Fin 2 → ℤ) (t : ℝ) :
    resA m t =
      @dite _ (∃ k : ℕ, m = resM k) (Classical.propDecidable _)
        (fun h ↦ (resP (Nat.find h) t : ℂ)) fun _ ↦
          @dite _ (∃ k : ℕ, m = resM k - resL k) (Classical.propDecidable _)
            (fun h ↦ (resS (Nat.find h) t : ℂ)) fun _ ↦ 0 := rfl

/-- Evaluation of `resA` on a primary mode `resM k`. -/
@[simp, grind =]
theorem resA_resM (k : ℕ) (t : ℝ) : resA (resM k) t = (resP k t : ℂ) := by
  have hex : ∃ j : ℕ, resM k = resM j := ⟨k, rfl⟩
  rw [resA_def, dite_eq_left hex, resM_injective (Nat.find_spec hex).symm]

/-- Evaluation of `resA` on a secondary mode `resM k - resL k`. -/
@[simp, grind =]
theorem resA_resM_sub_resL (k : ℕ) (t : ℝ) : resA (resM k - resL k) t = (resS k t : ℂ) := by
  have hnotM : ¬ ∃ j : ℕ, resM k - resL k = resM j :=
    fun ⟨j, hj⟩ ↦ resM_ne_resM_sub_resL j k hj.symm
  have hexS : ∃ j : ℕ, resM k - resL k = resM j - resL j := ⟨k, rfl⟩
  rw [resA_def, dite_eq_right hnotM, dite_eq_left hexS,
    resM_sub_resL_injective (Nat.find_spec hexS).symm]

/-- Outside `Λ' ∪ Σ = lambdaPrimeSet resM ∪ sigmaSet resM resL`, `resA m` vanishes identically. -/
theorem resA_eq_zero_of_notMem {m : Fin 2 → ℤ}
    (hm : m ∉ lambdaPrimeSet resM ∪ sigmaSet resM resL) (t : ℝ) : resA m t = 0 := by
  rw [resA_def, dite_eq_right fun h ↦ hm (Or.inl (mem_lambdaPrimeSet_iff.mpr h)),
    dite_eq_right fun h ↦ hm (Or.inr (mem_sigmaSet_iff.mpr h))]

private lemma resA_trichotomy (m : Fin 2 → ℤ) :
    (∃ k : ℕ, m = resM k) ∨ (∃ k : ℕ, m = resM k - resL k) ∨
      m ∉ lambdaPrimeSet resM ∪ sigmaSet resM resL := by
  by_cases hM : ∃ k : ℕ, m = resM k
  · exact Or.inl hM
  · by_cases hS : ∃ k : ℕ, m = resM k - resL k
    · exact Or.inr (Or.inl hS)
    · exact Or.inr (Or.inr fun h ↦ h.elim (hM ∘ mem_lambdaPrimeSet_iff.mp)
        (hS ∘ mem_sigmaSet_iff.mp))

/-- Reality of `resA m t` under complex conjugation. -/
@[simp, grind =]
theorem conj_resA (m : Fin 2 → ℤ) (t : ℝ) : starRingEnd ℂ (resA m t) = resA m t := by
  rcases resA_trichotomy m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hm
  · rw [resA_resM, Complex.conj_ofReal]
  · rw [resA_resM_sub_resL, Complex.conj_ofReal]
  · simp [resA_eq_zero_of_notMem hm]

/-- Smoothness (`ContDiff ℝ n`) of every lattice mode trajectory `resA m`. -/
@[fun_prop]
theorem contDiff_resA (m : Fin 2 → ℤ) {n : ℕ∞} : ContDiff ℝ n (resA m) := by
  rcases resA_trichotomy m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hm
  · rw [show resA (resM k) = Complex.ofRealCLM ∘ resP k from funext (resA_resM k)]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_resP k)
  · rw [show resA (resM k - resL k) = Complex.ofRealCLM ∘ resS k from funext (resA_resM_sub_resL k)]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_resS k)
  · rw [show resA m = fun _ ↦ 0 from funext (resA_eq_zero_of_notMem hm)]; exact contDiff_const

/-- Continuity of `resA m`. -/
@[fun_prop]
theorem continuous_resA (m : Fin 2 → ℤ) : Continuous (resA m) :=
  (contDiff_resA m (n := 0)).continuous

/-- Uniform amplitude bound `‖resA m t‖ ≤ 1`. -/
theorem norm_resA_le_one (m : Fin 2 → ℤ) (t : ℝ) : ‖resA m t‖ ≤ 1 := by
  rcases resA_trichotomy m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hm
  · rw [resA_resM, Complex.norm_real, Real.norm_eq_abs]; exact abs_resP_le_one k t
  · rw [resA_resM_sub_resL, Complex.norm_real, Real.norm_eq_abs]; exact abs_resS_le_one k t
  · simp [resA_eq_zero_of_notMem hm]

/-- Active-mode support at time `t`: `resA m t = 0` outside `finsetE resM resL (stageIdx t)`. -/
theorem resA_eq_zero_of_notMem_finsetE {m : Fin 2 → ℤ} {t : ℝ}
    (hm : m ∉ finsetE resM resL (stageIdx t)) : resA m t = 0 := by
  set n := stageIdx t
  rw [mem_finsetE_iff] at hm; push Not at hm
  rcases resA_trichotomy m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hnot
  · have hk0 : k ≠ n := fun h ↦ hm.1 (congrArg resM h)
    have hk1 : k ≠ n + 1 := fun h ↦ hm.2.2.1 (congrArg resM h)
    have hk2 : k ≠ n + 2 := fun h ↦ hm.2.2.2.2 (congrArg resM h)
    rw [resA_resM, Complex.ofReal_eq_zero]
    by_cases ht0 : 0 ≤ t
    · exact resP_eq_zero_of_stage n (by omega)
        ⟨(stageTime_stageIdx_mem ht0).1, (stageTime_stageIdx_mem ht0).2.le⟩
    · have : n = 0 := by simp [n, stageIdx_def, ht0]
      exact resP_eq_zero_of_nonpos (by omega) (le_of_not_ge ht0)
  · have hk0 : k ≠ n := fun h ↦ hm.2.1 (congrArg (fun j ↦ resM j - resL j) h)
    have hk1 : k ≠ n + 1 := fun h ↦ hm.2.2.2.1 (congrArg (fun j ↦ resM j - resL j) h)
    rw [resA_resM_sub_resL, Complex.ofReal_eq_zero]
    by_cases ht0 : 0 ≤ t
    · exact resS_eq_zero_of_stage n (by omega)
        ⟨(stageTime_stageIdx_mem ht0).1, (stageTime_stageIdx_mem ht0).2.le⟩
    · have : n = 0 := by simp [n, stageIdx_def, ht0]
      exact resS_eq_zero_of_nonpos (by omega) (le_of_not_ge ht0)
  · exact resA_eq_zero_of_notMem hnot t

/-- Exact $\ell^2$ norm conservation for `resA`:
`∑ m ∈ finsetE resM resL (stageIdx t), ‖resA m t‖ ^ 2 = 1`. -/
theorem sum_norm_resA_sq (t : ℝ) :
    ∑ m ∈ finsetE resM resL (stageIdx t), ‖resA m t‖ ^ 2 = 1 := by
  set n := stageIdx t
  have hm := resM_injective; have hs := resM_sub_resL_injective; have hne := resM_ne_resM_sub_resL
  rw [finsetE_def, Finset.sum_insert (by simp [hne n n, hm.ne (by omega : n ≠ n + 1),
      hne n (n + 1), hm.ne (by omega : n ≠ n + 2)]),
    Finset.sum_insert (by simp [(hne (n + 1) n).symm, hs.ne (by omega : n ≠ n + 1),
      (hne (n + 2) n).symm]),
    Finset.sum_insert (by simp [hne (n + 1) (n + 1), hm.ne (by omega : n + 1 ≠ n + 2)]),
    Finset.sum_insert (Finset.notMem_singleton.mpr (hne (n + 2) (n + 1)).symm),
    Finset.sum_singleton, resA_resM, resA_resM_sub_resL, resA_resM, resA_resM_sub_resL, resA_resM]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  by_cases ht0 : 0 ≤ t
  · have ⟨hlo, hhi⟩ := stageTime_stageIdx_mem ht0
    linarith [sum_sq_res_stage n ⟨hlo, hhi.le⟩]
  · have hn0 : n = 0 := by simp [n, stageIdx_def, ht0]
    rw [hn0]; linarith [sum_sq_res_nonpos (le_of_not_ge ht0)]

/-- Norm equality `normZ (resM k - resL k) = normZ (resM (k + 1))`. -/
theorem normZ_resM_sub_resL (k : ℕ) : normZ (resM k - resL k) = normZ (resM (k + 1)) := by
  have horth : dotZ (resM k) (resL k) = 0 := (dotZ_resM_resL_eq_zero_iff k k).mpr rfl
  rw [normZ_def, normZ_def, sub_eq_add_neg,
    normSqZ_add_of_dotZ_zero (by rw [dotZ_neg_right, horth, neg_zero]), normSqZ_neg,
    resM_succ, normSqZ_add_of_dotZ_zero horth]

private lemma normZ_resM_le_of_mem_finsetE {N : ℕ} {t : ℝ} (ht : stageTime N ≤ t)
    {m : Fin 2 → ℤ} (hm : m ∈ finsetE resM resL (stageIdx t)) :
    normZ (resM N) ≤ normZ m := by
  have hN : N ≤ stageIdx t := Nat.lt_succ_iff.mp (stageTime_strictMono.lt_iff_lt.mp
    (ht.trans_lt (stageTime_stageIdx_mem ((stageTime_nonneg N).trans ht)).2))
  rcases mem_finsetE_iff.mp hm with rfl | rfl | rfl | rfl | rfl <;>
    (try rw [normZ_resM_sub_resL]) <;> exact normZ_resM_strictMono.monotone (by omega)

/-- High-frequency support propagation for `resA`: when `stageTime N ≤ t` and
`normZ m < normZ (resM N)`, `resA m t = 0`. -/
theorem resA_eq_zero_of_normZ_lt {N : ℕ} {t : ℝ} (ht : stageTime N ≤ t)
    {m : Fin 2 → ℤ} (hm : normZ m < normZ (resM N)) : resA m t = 0 :=
  resA_eq_zero_of_notMem_finsetE fun hmem ↦ (normZ_resM_le_of_mem_finsetE ht hmem).not_gt hm

/-- High-frequency norm lower bound for `resA`: when `stageTime N ≤ t`, there exists an active
mode `m ∈ finsetE resM resL (stageIdx t)` with `normZ (resM N) ≤ normZ m` and
`1 / 3 ≤ ‖resA m t‖`. -/
theorem exists_norm_resA_ge {N : ℕ} {t : ℝ} (ht : stageTime N ≤ t) :
    ∃ m ∈ finsetE resM resL (stageIdx t),
      normZ (resM N) ≤ normZ m ∧ (1 / 3 : ℝ) ≤ ‖resA m t‖ := by
  by_contra hnot; push Not at hnot
  have hsq : ∀ m ∈ finsetE resM resL (stageIdx t), ‖resA m t‖ ^ 2 ≤ (1 / 9 : ℝ) := fun m hm ↦ by
    nlinarith [norm_nonneg (resA m t), (hnot m hm (normZ_resM_le_of_mem_finsetE ht hm)).le]
  have hsum : ∑ m ∈ finsetE resM resL (stageIdx t), ‖resA m t‖ ^ 2 ≤ 5 / 9 :=
    (Finset.sum_le_sum hsq).trans_eq
      (by rw [Finset.sum_const, card_finsetE_eq, nsmul_eq_mul]; norm_num)
  linarith [sum_norm_resA_sq t]

private lemma sum_filter_finsetE_eq_of_subset (t : ℝ) (n : Fin 2 → ℤ)
    (P : (Fin 2 → ℤ) → Prop) [DecidablePred P] {F : Finset (Fin 2 → ℤ)}
    (hEF : finsetE resM resL (stageIdx t) ⊆ F) :
    (∑ m ∈ finsetE resM resL (stageIdx t) with P m, resA m t * (potV (n - m) t : ℂ)) =
      ∑ m ∈ F with P m, resA m t * (potV (n - m) t : ℂ) :=
  Finset.sum_subset (Finset.filter_subset_filter _ hEF) fun m hmF hmE ↦ by
    rw [resA_eq_zero_of_notMem_finsetE fun hm ↦
      hmE (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hmF).2⟩), zero_mul]

/-- Global $(\mathcal{RFS})$ differential equation satisfied by `resA`. -/
theorem hasDerivAt_resA (n : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (resA n)
      ((∑ m ∈ finsetE resM resL (stageIdx t) with m ∈ gammaResPlus n,
          resA m t * (potV (n - m) t : ℂ)) -
        (∑ m ∈ finsetE resM resL (stageIdx t) with m ∈ gammaResMinus n,
          resA m t * (potV (n - m) t : ℂ))) t := by
  set E := finsetE resM resL (stageIdx t)
  have ha : ∀ x, x ∉ lambdaPrimeSet resM ∪ sigmaSet resM resL → resA x t = 0 :=
    fun _ hx ↦ resA_eq_zero_of_notMem hx t
  have hv : ∀ x, x ∉ lambdaSet resL → (potV x t : ℂ) = 0 := fun x hx ↦ by
    rw [potV_eq_zero_of_forall_ne (fun k ↦ ⟨fun h ↦ hx (mem_lambdaSet_iff.mpr ⟨k, Or.inl h⟩),
      fun h ↦ hx (mem_lambdaSet_iff.mpr ⟨k, Or.inr h⟩)⟩) t, Complex.ofReal_zero]
  have hvsym : ∀ x, (potV (-x) t : ℂ) = (potV x t : ℂ) := fun x ↦ by rw [potV_neg]
  rcases resA_trichotomy n with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hn
  · let F := insert (resM (k - 1)) (insert (resM (k + 1)) (insert (resM k - resL k) E))
    have hEF : E ⊆ F :=
      (Finset.subset_insert _ _).trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    rw [sum_filter_finsetE_eq_of_subset t (resM k) (· ∈ gammaResPlus (resM k)) hEF,
      sum_filter_finsetE_eq_of_subset t (resM k) (· ∈ gammaResMinus (resM k)) hEF,
      rfsSum_m_eq ha hv hvsym F k (fun _ ↦ Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
      show resA (resM k) = Complex.ofRealCLM ∘ resP k from funext (resA_resM k)]
    have hrhs : (if k = 0 then (0 : ℂ) else resA (resM (k - 1)) t * (potV (resL (k - 1)) t : ℂ)) -
        resA (resM (k + 1)) t * (potV (resL k) t : ℂ) -
        resA (resM k - resL k) t * (potV (resL k) t : ℂ) =
      Complex.ofRealCLM ((if k = 0 then 0 else resP (k - 1) t * potR (k - 1) t) -
        resP (k + 1) t * potR k t - resS k t * potR k t) := by
      rw [resA_resM, resA_resM_sub_resL, potV_resL, Complex.ofRealCLM_apply]
      split_ifs <;> [simp; (rw [resA_resM, potV_resL]; push_cast; rfl)]
    rw [hrhs]; exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_resP k t)
  · have hEF : E ⊆ insert (resM k) E := Finset.subset_insert _ _
    rw [sum_filter_finsetE_eq_of_subset t _ (· ∈ gammaResPlus (resM k - resL k)) hEF,
      sum_filter_finsetE_eq_of_subset t _ (· ∈ gammaResMinus (resM k - resL k)) hEF,
      rfsSum_m_sub_l_eq ha hv hvsym _ k (Finset.mem_insert_self _ _),
      show resA (resM k - resL k) = Complex.ofRealCLM ∘ resS k from funext (resA_resM_sub_resL k),
      resA_resM, potV_resL, ← Complex.ofReal_mul]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_resS k t)
  · rw [show resA n = fun _ ↦ 0 from funext (resA_eq_zero_of_notMem hn),
      Finset.sum_eq_zero fun m hm ↦
        rfsStepZeroOutside ha hv hn m (Or.inl (Finset.mem_filter.mp hm).2),
      Finset.sum_eq_zero fun m hm ↦
        rfsStepZeroOutside ha hv hn m (Or.inr (Finset.mem_filter.mp hm).2), sub_self]
    exact hasDerivAt_const t 0

/-! ### 3. Section 4.2 Oscillatory Integrals and Active-Mode Localization -/

private lemma norm_integral_cexp_I_mul_le {ξ : ℝ} (hξ : ξ ≠ 0) (c d : ℝ) :
    ‖∫ σ in c..d, Complex.exp (Complex.I * (ξ : ℂ) * (σ : ℂ))‖ ≤ 2 / |ξ| := by
  let z : ℂ := Complex.I * (ξ : ℂ)
  have hnorm_z : ‖z‖ = |ξ| := by simp [z]
  have hz : z ≠ 0 := fun h0 ↦ hξ (abs_eq_zero.mp (by rw [← hnorm_z, h0, norm_zero]))
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun w : ℝ ↦ Complex.exp (z * (w : ℂ)) / z) (Complex.exp (z * (u : ℂ))) u := by
    intro u
    have hlin : HasDerivAt (fun w : ℝ ↦ z * (w : ℂ)) z u := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id u)).const_mul z
    simpa [mul_div_cancel_right₀ _ hz] using hlin.cexp.div_const z
  have heq : (∫ σ in c..d, Complex.exp (Complex.I * (ξ : ℂ) * (σ : ℂ))) =
      (Complex.exp (z * (d : ℂ)) - Complex.exp (z * (c : ℂ))) / z := by
    simpa [z, sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable c d)
  have hunit (u : ℝ) : ‖Complex.exp (z * (u : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp [z]
  rw [heq, norm_div, hnorm_z]
  exact div_le_div_of_nonneg_right
    (by linarith [norm_sub_le (Complex.exp (z * (d : ℂ))) (Complex.exp (z * (c : ℂ))),
      hunit d, hunit c]) (abs_nonneg ξ)

private lemma norm_integral_const_exp_le {α : ℂ} (hα : ‖α‖ ≤ 1) {ω : ℤ} (hω : ω ≠ 0) (c d : ℝ) :
    ‖∫ σ in c..d, α * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))‖ ≤ 2 := by
  have hω_abs : (1 : ℝ) ≤ |(ω : ℝ)| := by exact_mod_cast Int.one_le_abs hω
  have hξ : -(ω : ℝ) ≠ 0 := fun h ↦ by linarith [abs_eq_zero.mpr (neg_eq_zero.mp h)]
  simp_rw [show ∀ σ : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ)) =
      Complex.exp (Complex.I * ((-(ω : ℝ) : ℝ) : ℂ) * (σ : ℂ)) from
        fun _ ↦ by congr 1; push_cast; ring,
    intervalIntegral.integral_const_mul, norm_mul]
  have hb := norm_integral_cexp_I_mul_le hξ c d; rw [abs_neg] at hb
  exact (mul_le_mul hα (hb.trans (div_le_self zero_le_two hω_abs))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)

private lemma clamp_subinterval {s t a b : ℝ} (hab : a ≤ b) :
    max s (min t a) ≤ max s (min t b) ∧
      (max s (min t a) = max s (min t b) ∨
        (a ≤ max s (min t a) ∧ max s (min t a) ≤ max s (min t b) ∧ max s (min t b) ≤ b)) := by
  have hle : max s (min t a) ≤ max s (min t b) := max_le_max_left s (min_le_min_left t hab)
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact ⟨hle, Or.inl heq⟩
  · refine ⟨hle, Or.inr ⟨?_, hle, ?_⟩⟩
    · by_cases hta : t ≤ a
      · rw [min_eq_left hta, min_eq_left (hta.trans hab)] at hlt; exact hlt.false.elim
      · rw [min_eq_right (le_of_not_ge hta)]; exact le_max_right s a
    · by_cases hsb : min t b ≤ s
      · linarith [max_eq_left hsb, le_max_left s (min t a)]
      · rw [max_eq_right (le_of_not_ge hsb)]; exact min_le_right t b

private lemma norm_integral_four_pieces_le {h : ℝ → ℂ} (hh : Continuous h)
    {a₀ a₁ a₂ a₃ s t B₁ B₂ B₃ B₄ : ℝ}
    (ha₀s : a₀ ≤ s) (hst : s ≤ t) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄)
    (hb1 : ∀ c d, a₀ ≤ c → c ≤ d → d ≤ a₁ → ‖∫ σ in c..d, h σ‖ ≤ B₁)
    (hb2 : ∀ c d, a₁ ≤ c → c ≤ d → d ≤ a₂ → ‖∫ σ in c..d, h σ‖ ≤ B₂)
    (hb3 : ∀ c d, a₂ ≤ c → c ≤ d → d ≤ a₃ → ‖∫ σ in c..d, h σ‖ ≤ B₃)
    (hb4 : ∀ c d, a₃ ≤ c → c ≤ d → d ≤ t → ‖∫ σ in c..d, h σ‖ ≤ B₄) :
    ‖∫ σ in s..t, h σ‖ ≤ B₁ + B₂ + B₃ + B₄ := by
  let p₁ := max s (min t a₁); let p₂ := max s (min t a₂); let p₃ := max s (min t a₃)
  have hp₀ : max s (min t a₀) = s := by rw [min_eq_right (ha₀s.trans hst), max_eq_left ha₀s]
  have hi : ∀ u v, IntervalIntegrable h volume u v := fun u v ↦ hh.intervalIntegrable u v
  have hdecomp : (∫ σ in s..t, h σ) =
      (∫ σ in s..p₁, h σ) + (∫ σ in p₁..p₂, h σ) +
        (∫ σ in p₂..p₃, h σ) + (∫ σ in p₃..t, h σ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi s p₁) (hi p₁ p₂),
      intervalIntegral.integral_add_adjacent_intervals (hi s p₂) (hi p₂ p₃),
      intervalIntegral.integral_add_adjacent_intervals (hi s p₃) (hi p₃ t)]
  have hpiece {x y B : ℝ} (hxy : x ≤ y) (hB : 0 ≤ B)
      (hb : ∀ c d, x ≤ c → c ≤ d → d ≤ y → ‖∫ σ in c..d, h σ‖ ≤ B) :
      ‖∫ σ in (max s (min t x))..(max s (min t y)), h σ‖ ≤ B := by
    rcases (clamp_subinterval (s := s) (t := t) hxy).2 with heq | ⟨hc, hcd, hd⟩
    · rw [heq, intervalIntegral.integral_same, norm_zero]; exact hB
    · exact hb _ _ hc hcd hd
  have h1 := hp₀ ▸ hpiece h01 hB₁ hb1
  have h2 := hpiece h12 hB₂ hb2
  have h3 := hpiece h23 hB₃ hb3
  have h4 : ‖∫ σ in p₃..t, h σ‖ ≤ B₄ := by
    by_cases ht3 : t ≤ a₃
    · rw [show p₃ = t by dsimp [p₃]; rw [min_eq_left ht3, max_eq_right hst],
        intervalIntegral.integral_same, norm_zero]; exact hB₄
    · have hp3_eq : p₃ = max s a₃ := by dsimp [p₃]; rw [min_eq_right (le_of_not_ge ht3)]
      exact hb4 p₃ t (hp3_eq ▸ le_max_right s a₃) (hp3_eq ▸ max_le hst (le_of_not_ge ht3)) le_rfl
  rw [hdecomp]
  linarith [norm_add_le ((∫ σ in s..p₁, h σ) + (∫ σ in p₁..p₂, h σ) + (∫ σ in p₂..p₃, h σ))
      (∫ σ in p₃..t, h σ),
    norm_add_le ((∫ σ in s..p₁, h σ) + (∫ σ in p₁..p₂, h σ)) (∫ σ in p₂..p₃, h σ),
    norm_add_le (∫ σ in s..p₁, h σ) (∫ σ in p₁..p₂, h σ)]

private lemma integral_bumpUnit_plateau {a b amp : ℝ} (hab : 2 ≤ b - a) {σ : ℝ}
    (hσ1 : a + 1 ≤ σ) (hσ2 : σ ≤ b - 1) :
    ∫ τ in a..σ, bumpUnit a b amp τ = (amp / 2 - amp * (a + 1)) + amp * σ := by
  have hi : ∀ u v, IntervalIntegrable (bumpUnit a b amp) volume u v :=
    fun u v ↦ (continuous_bumpUnit a b amp).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (a + 1)) (hi (a + 1) σ)]
  have hleft : (∫ τ in a..(a + 1), bumpUnit a b amp τ) = amp * (1 / 2) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ amp * Real.smoothTransition (t - a))
      (fun t ht ↦ bumpUnit_eq_left_ramp hab ((uIcc_of_le (by linarith : a ≤ a + 1)) ▸ ht).2),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right Real.smoothTransition a]
    simp [integral_smoothTransition_unit]
  have hmid : (∫ τ in (a + 1)..σ, bumpUnit a b amp τ) = amp * (σ - (a + 1)) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ amp)
      (fun t ht ↦ bumpUnit_eq_plateau ((uIcc_of_le hσ1) ▸ ht).1
        (((uIcc_of_le hσ1) ▸ ht).2.trans hσ2)), intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hleft, hmid]; ring

private lemma exists_transferExpMat_exp_decomp {v : Fin 3 → ℝ}
    (hv : ∑ j : Fin 3, v j ^ 2 ≤ 1) (i : Fin 3) :
    ∃ c₀ c₁ c₂ : ℂ, ‖c₀‖ ≤ 1 ∧ ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 ∧
      ∀ T : ℝ, (((transferExpMat T).mulVec v i : ℝ) : ℂ) =
        c₀ + c₁ * Complex.exp (Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) +
          c₂ * Complex.exp (-Complex.I * ((Real.sqrt 2 * T : ℝ) : ℂ)) := by
  rw [Fin.sum_univ_three] at hv
  have hv0 : |v 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)],
    by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]⟩
  have hv1 : |v 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)],
    by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]⟩
  have hv2 : |v 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)],
    by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩
  have hsum02 : |v 0 + v 2| ≤ Real.sqrt 2 := abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 1)])
    (by positivity))
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hdiv_v1 : |v 1 / (2 * Real.sqrt 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2),
      div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hdiv_02 : |(v 0 + v 2) / (2 * Real.sqrt 2)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2),
      div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h02_4 : |(v 0 + v 2) / 4| ≤ 1 / 2 := by
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]; linarith [abs_add_le (v 0) (v 2)]
  have hv1_2 : |v 1 / 2| ≤ 1 / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hpair (x y : ℝ) (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1 / 2) :
      ‖(x : ℂ) + Complex.I * (y : ℂ)‖ ≤ 1 ∧ ‖(x : ℂ) - Complex.I * (y : ℂ)‖ ≤ 1 := by
    have h1 := norm_add_le (x : ℂ) (Complex.I * (y : ℂ))
    have h2 := norm_sub_le (x : ℂ) (Complex.I * (y : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    exact ⟨by linarith, by linarith⟩
  refine ⟨_, _, _, ?_, ?_, ?_, fun T ↦ transferExpMat_mulVec_eq_exp_sum T v i⟩
  · fin_cases i
    · change ‖(((v 0 - v 2 : ℝ) : ℂ) / 2)‖ ≤ 1
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      linarith [abs_sub (v 0) (v 2)]
    · simp
    · change ‖(((v 2 - v 0 : ℝ) : ℂ) / 2)‖ ≤ 1
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      linarith [abs_sub (v 2) (v 0)]
  · fin_cases i
    · simpa [div_eq_mul_inv, mul_assoc] using (hpair _ _ h02_4 hdiv_v1).2
    · simpa [div_eq_mul_inv, mul_assoc] using (hpair _ _ hv1_2 hdiv_02).1
    · simpa [div_eq_mul_inv, mul_assoc] using (hpair _ _ h02_4 hdiv_v1).2
  · fin_cases i
    · simpa [div_eq_mul_inv, mul_assoc] using (hpair _ _ h02_4 hdiv_v1).1
    · simpa [div_eq_mul_inv, mul_assoc] using (hpair _ _ hv1_2 hdiv_02).2
    · simpa [div_eq_mul_inv, mul_assoc] using (hpair _ _ h02_4 hdiv_v1).1

private lemma norm_integral_mul_cexp_le_four {d : ℂ} (hd : ‖d‖ ≤ 1) {ξ : ℝ}
    (hξ : (1 / 2 : ℝ) ≤ |ξ|) (p q : ℝ) :
    ‖∫ σ in p..q, d * Complex.exp (Complex.I * (ξ : ℂ) * (σ : ℂ))‖ ≤ 4 := by
  rw [intervalIntegral.integral_const_mul, norm_mul]
  have hne : ξ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hξ; norm_num at hξ
  have hle4 : 2 / |ξ| ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  exact (mul_le_mul hd ((norm_integral_cexp_I_mul_le hne p q).trans hle4)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 4)

/-- Single-substep oscillatory integral bound: on `[a, b]` with `2 ≤ b - a` and
`0 ≤ amp ≤ 8 * betaSeq j`, for any unit-ball vector `v` (`∑ i, v i ^ 2 ≤ 1`), component
`i : Fin 3`, nonzero integer frequency `ω ≠ 0`, and `a ≤ c ≤ d ≤ b`, the oscillatory integral
has norm at most `12`. -/
theorem norm_integral_transferExpMat_bumpUnit_exp_le {a b amp : ℝ} {j : ℕ}
    (hab : 2 ≤ b - a) (hamp0 : 0 ≤ amp) (hamp : amp ≤ 8 * betaSeq j)
    {v : Fin 3 → ℝ} (hv : ∑ k : Fin 3, v k ^ 2 ≤ 1) (i : Fin 3)
    {ω : ℤ} (hω : ω ≠ 0) {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ‖∫ σ in c..d,
        (((transferExpMat (∫ τ in a..σ, bumpUnit a b amp τ)).mulVec v i : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))‖ ≤ 12 := by
  let g : ℝ → ℂ := fun σ ↦
    (((transferExpMat (∫ τ in a..σ, bumpUnit a b amp τ)).mulVec v i : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))
  have hg_cont : Continuous g := by
    have hY := hasDerivAt_transferExpMat_integral (continuous_bumpUnit a b amp) a v
    refine (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun σ ↦
      ((hasDerivWithinAt_pi.mp (hY σ).hasDerivWithinAt i).hasDerivAt univ_mem).continuousAt)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hramp : ∀ p q : ℝ, p ≤ q → q - p ≤ 1 → ‖∫ σ in p..q, g σ‖ ≤ 1 := fun p q hpq hlen ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun σ _ ↦ ?_).trans ?_
    · simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      simpa using abs_transferExpMat_mulVec_le_one _ hv i
    · rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr hpq)]
  refine (norm_integral_four_pieces_le hg_cont
    (a₁ := a + 1) (a₂ := b - 1) (a₃ := b) (B₁ := 1) (B₂ := 10) (B₃ := 1) (B₄ := 0)
    hac hcd (by linarith) (by linarith) (by linarith)
    zero_le_one (by norm_num) zero_le_one (le_refl 0)
    (fun p q _ hpq _ ↦ hramp p q hpq (by linarith)) (fun p q ha1p hpq hqb1 ↦ ?_)
    (fun p q _ hpq _ ↦ hramp p q hpq (by linarith)) fun p q hbp hpq hqd ↦ by
      rw [le_antisymm (hpq.trans (hqd.trans hdb)) hbp, le_antisymm (hqd.trans hdb) (hbp.trans hpq),
        intervalIntegral.integral_same, norm_zero]).trans (by norm_num)
  obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hexp_sum⟩ := exists_transferExpMat_exp_decomp hv i
  let θ₀ : ℝ := Real.sqrt 2 * (amp / 2 - amp * (a + 1)); let f : ℝ := Real.sqrt 2 * amp
  let d₁ : ℂ := c₁ * Complex.exp (Complex.I * (θ₀ : ℂ))
  let d₂ : ℂ := c₂ * Complex.exp (-Complex.I * (θ₀ : ℂ))
  have hcongr : EqOn g
      (fun σ ↦ c₀ * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ)) +
        d₁ * Complex.exp (Complex.I * ((f - (ω : ℝ) : ℝ) : ℂ) * (σ : ℂ)) +
        d₂ * Complex.exp (Complex.I * ((-f - (ω : ℝ) : ℝ) : ℂ) * (σ : ℂ))) (uIcc p q) := by
    rw [uIcc_of_le hpq]; intro σ hσ
    have hT := integral_bumpUnit_plateau (amp := amp) hab (ha1p.trans hσ.1) (hσ.2.trans hqb1)
    dsimp only [g]; rw [hT, hexp_sum, show Real.sqrt 2 * ((amp / 2 - amp * (a + 1)) + amp * σ) =
      θ₀ + f * σ by simp only [θ₀, f]; ring]
    have he1 : Complex.exp (Complex.I * ((θ₀ + f * σ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ)) = Complex.exp (Complex.I * (θ₀ : ℂ)) *
          Complex.exp (Complex.I * ((f - (ω : ℝ) : ℝ) : ℂ) * (σ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-Complex.I * ((θ₀ + f * σ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ)) = Complex.exp (-Complex.I * (θ₀ : ℂ)) *
          Complex.exp (Complex.I * ((-f - (ω : ℝ) : ℝ) : ℂ) * (σ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [d₁, d₂, add_mul]; rw [mul_assoc c₁, he1, mul_assoc c₂, he2]; ring
  have hf_lt : f < 1 / 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [betaSeq_lt_inv_thousand j, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hf_nn : 0 ≤ f := mul_nonneg (by positivity) hamp0
  have hω_abs : (1 : ℝ) ≤ |(ω : ℝ)| := by exact_mod_cast Int.one_le_abs hω
  have hfreq1 : (1 / 2 : ℝ) ≤ |f - (ω : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (ω : ℝ) f
    rw [abs_sub_comm, abs_of_nonneg hf_nn] at h; linarith
  have hfreq2 : (1 / 2 : ℝ) ≤ |-f - (ω : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (-(ω : ℝ)) f
    rw [show -(ω : ℝ) - f = -f - (ω : ℝ) by ring, abs_neg, abs_of_nonneg hf_nn] at h; linarith
  have hd1 : ‖d₁‖ ≤ 1 := by rw [norm_mul, Complex.norm_exp]; simp [hc₁]
  have hd2 : ‖d₂‖ ≤ 1 := by rw [norm_mul, Complex.norm_exp]; simp [hc₂]
  have hi_exp : ∀ (α : ℂ) (z : ℂ), IntervalIntegrable
      (fun σ : ℝ ↦ α * Complex.exp (z * (σ : ℂ))) volume p q := fun _ _ ↦
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable p q
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add ((hi_exp c₀ _).add (hi_exp d₁ _)) (hi_exp d₂ _),
    intervalIntegral.integral_add (hi_exp c₀ _) (hi_exp d₁ _)]
  exact (norm_add₃_le).trans (by linarith [norm_integral_const_exp_le hc₀ hω p q,
    norm_integral_mul_cexp_le_four hd1 hfreq1 p q, norm_integral_mul_cexp_le_four hd2 hfreq2 p q])

private def oscTerm (f : ℝ → ℝ) (ω : ℤ) (σ : ℝ) : ℂ :=
  (f σ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))

private lemma norm_osc_zero {f : ℝ → ℝ} {ω : ℤ} {c d : ℝ} (hcd : c ≤ d)
    (hf : ∀ σ ∈ Icc c d, f σ = 0) : ‖∫ σ in c..d, oscTerm f ω σ‖ ≤ 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun σ hσ ↦ ?_,
    intervalIntegral.integral_zero, norm_zero]
  rw [uIcc_of_le hcd] at hσ; simp [oscTerm, hf σ hσ]

private lemma norm_osc_const {f : ℝ → ℝ} {r : ℝ} (hr : |r| ≤ 1) {ω : ℤ} (hω : ω ≠ 0)
    {c d : ℝ} (hcd : c ≤ d) (hf : ∀ σ ∈ Icc c d, f σ = r) :
    ‖∫ σ in c..d, oscTerm f ω σ‖ ≤ 2 := by
  have hcongr : EqOn (oscTerm f ω)
      (fun σ ↦ (r : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))) (uIcc c d) := by
    rw [uIcc_of_le hcd]; intro σ hσ; simp [oscTerm, hf σ hσ]
  rw [intervalIntegral.integral_congr hcongr]
  exact norm_integral_const_exp_le (by simpa [Complex.norm_real] using hr) hω c d

private lemma norm_osc_propagator {f : ℝ → ℝ} {a b amp : ℝ} {j : ℕ}
    (hab : 2 ≤ b - a) (hamp0 : 0 ≤ amp)
    (hpot : ∀ τ ∈ Icc a b, potR j τ = bumpUnit a b amp τ)
    {v : Fin 3 → ℝ} (hv : ∑ k : Fin 3, v k ^ 2 ≤ 1) (i : Fin 3) {ω : ℤ} (hω : ω ≠ 0)
    {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf : ∀ σ ∈ Icc c d, f σ = (transferExpMat (∫ τ in a..σ, potR j τ)).mulVec v i) :
    ‖∫ σ in c..d, oscTerm f ω σ‖ ≤ 12 := by
  have hamp : amp ≤ 8 * betaSeq j := by
    have hmid := hpot (a + 1) ⟨by linarith, by linarith⟩
    rw [bumpUnit_eq_plateau le_rfl (by linarith)] at hmid
    exact hmid ▸ potR_le j (a + 1)
  have hcongr : EqOn (oscTerm f ω)
      (fun σ ↦ (((transferExpMat (∫ τ in a..σ, bumpUnit a b amp τ)).mulVec v i : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))) (uIcc c d) := by
    rw [uIcc_of_le hcd]; intro σ hσ
    dsimp only [oscTerm]; rw [hf σ hσ]; congr 4; refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (hac.trans hσ.1)]
    exact fun τ hτ ↦ hpot τ ⟨hτ.1, hτ.2.trans (hσ.2.trans hdb)⟩
  rw [intervalIntegral.integral_congr hcongr]
  exact norm_integral_transferExpMat_bumpUnit_exp_le hab hamp0 hamp hv i hω hac hcd hdb

private lemma osc_sub1 (j : ℕ) (i : Fin 3) {f : ℝ → ℝ} {ω : ℤ} (hω : ω ≠ 0)
    {c d : ℝ} (hc : stageTime j ≤ c) (hcd : c ≤ d) (hd : d ≤ midTime1 j)
    (hf : ∀ σ ∈ Icc (stageTime j) (midTime1 j),
      f σ = (![resP (j + 1) σ, resP j σ, resS j σ] : Fin 3 → ℝ) i) :
    ‖∫ σ in c..d, oscTerm f ω σ‖ ≤ 12 :=
  norm_osc_propagator (two_le_midTime1_sub_stageTime j)
    (mul_nonneg (by positivity) (betaSeq_nonneg j))
    (fun _ hτ ↦ potR_eq_on_substep1 j hτ.1 hτ.2) sum_sq_move1Init.le i hω hc hcd hd
    fun σ hσ ↦ (hf σ ⟨hc.trans hσ.1, hσ.2.trans hd⟩).trans
      (congrFun (res_substep1 j ⟨hc.trans hσ.1, hσ.2.trans hd⟩) i)

private lemma osc_sub2 (j : ℕ) (i : Fin 3) {f : ℝ → ℝ} {ω : ℤ} (hω : ω ≠ 0)
    {c d : ℝ} (hc : midTime1 j ≤ c) (hcd : c ≤ d) (hd : d ≤ midTime2 j)
    (hf : ∀ σ ∈ Icc (midTime1 j) (midTime2 j),
      f σ = (![resP (j + 2) σ, resP (j + 1) σ, resS (j + 1) σ] : Fin 3 → ℝ) i) :
    ‖∫ σ in c..d, oscTerm f ω σ‖ ≤ 12 :=
  norm_osc_propagator (two_le_midTime2_sub_midTime1 j)
    (mul_nonneg (by positivity) (betaSeq_nonneg (j + 1)))
    (fun _ hτ ↦ potR_succ_eq_on_substep2 j hτ.2)
    (sum_sq_move2Scaled.trans_le (by norm_num)) i hω hc hcd hd
    fun σ hσ ↦ (hf σ ⟨hc.trans hσ.1, hσ.2.trans hd⟩).trans
      (congrFun (res_substep2 j ⟨hc.trans hσ.1, hσ.2.trans hd⟩) i)

private lemma osc_sub3 (j : ℕ) (i : Fin 3) {f : ℝ → ℝ} {ω : ℤ} (hω : ω ≠ 0)
    {c d : ℝ} (hc : midTime2 j ≤ c) (hcd : c ≤ d) (hd : d ≤ stageTime (j + 1))
    (hf : ∀ σ ∈ Icc (midTime2 j) (stageTime (j + 1)),
      f σ = (![resP (j + 1) σ, resP j σ, resS j σ] : Fin 3 → ℝ) i) :
    ‖∫ σ in c..d, oscTerm f ω σ‖ ≤ 12 :=
  norm_osc_propagator (two_le_stageTime_succ_sub_midTime2 j)
    (mul_nonneg (by positivity) (betaSeq_nonneg j))
    (fun _ hτ ↦ potR_eq_on_substep3 j hτ.1)
    (sum_sq_move3Scaled.trans_le (by norm_num)) i hω hc hcd hd
    fun σ hσ ↦ (hf σ ⟨hc.trans hσ.1, hσ.2.trans hd⟩).trans
      (congrFun (res_substep3 j ⟨hc.trans hσ.1, hσ.2.trans hd⟩) i)

private lemma cont_osc {f : ℝ → ℝ} (hf : Continuous f) (ω : ℤ) : Continuous (oscTerm f ω) :=
  (Complex.continuous_ofReal.comp hf).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma norm_integral_resS_exp_le (k : ℕ) {ω : ℤ} (hω : ω ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖∫ σ in s..t, oscTerm (resS k) ω σ‖ ≤ 40 := by
  have htail : ∀ j u v, stageTime j ≤ u → u ≤ v → ‖∫ σ in u..v, oscTerm (resS j) ω σ‖ ≤ 26 :=
    fun j u v hju huv ↦ (norm_integral_four_pieces_le (cont_osc (continuous_resS j) ω) hju huv
      (stageTime_lt_midTime1 j).le (midTime1_lt_midTime2 j).le (midTime2_lt_stageTime_succ j).le
      (by norm_num) zero_le_two (by norm_num) (le_refl 0)
      (fun c d hc hcd hd ↦ osc_sub1 j 2 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd hd ↦ norm_osc_const inv_sqrt_two_le_one hω hcd
        fun σ hσ ↦ resS_eq_on_substep2 j ⟨hc.trans hσ.1, hσ.2.trans hd⟩)
      (fun c d hc hcd hd ↦ osc_sub3 j 2 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd _ ↦ norm_osc_zero hcd
        fun σ hσ ↦ resS_eq_zero_of_stageTime_succ_le j (hc.trans hσ.1))).trans (by norm_num)
  cases k with
  | zero => exact (htail 0 s t (by simpa using hs) hst).trans (by norm_num)
  | succ n =>
    refine (norm_integral_four_pieces_le (cont_osc (continuous_resS (n + 1)) ω) hs hst
      ((stageTime_nonneg n).trans (stageTime_lt_midTime1 n).le)
      (midTime1_lt_midTime2 n).le (midTime2_lt_stageTime_succ n).le
      (le_refl 0) (by norm_num) zero_le_two (by norm_num)
      (fun c d _ hcd hd ↦ norm_osc_zero hcd fun σ hσ ↦ by
        rw [resS_succ_def, ite_eq_left (hσ.2.trans hd)])
      (fun c d hc hcd hd ↦ osc_sub2 n 2 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd hd ↦ norm_osc_const (by norm_num) hω hcd
        fun σ hσ ↦ resS_succ_eq_on_substep3 n ⟨hc.trans hσ.1, hσ.2.trans hd⟩)
      (fun c d hc hcd _ ↦ htail (n + 1) c d hc hcd)).trans (by norm_num)

private lemma norm_integral_resP_exp_le (k : ℕ) {ω : ℤ} (hω : ω ≠ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖∫ σ in s..t, oscTerm (resP k) ω σ‖ ≤ 74 := by
  have htail0 : ∀ j u v, stageTime j ≤ u → u ≤ v → ‖∫ σ in u..v, oscTerm (resP j) ω σ‖ ≤ 24 :=
    fun j u v hju huv ↦ (norm_integral_four_pieces_le (cont_osc (continuous_resP j) ω) hju huv
      (stageTime_lt_midTime1 j).le (midTime1_lt_midTime2 j).le (midTime2_lt_stageTime_succ j).le
      (by norm_num) (le_refl 0) (by norm_num) (le_refl 0)
      (fun c d hc hcd hd ↦ osc_sub1 j 1 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd hd ↦ norm_osc_zero hcd fun σ hσ ↦
        resP_eq_zero_on_substep2 j (by omega) (by omega) ⟨hc.trans hσ.1, hσ.2.trans hd⟩)
      (fun c d hc hcd hd ↦ osc_sub3 j 1 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd _ ↦ norm_osc_zero hcd
        fun σ hσ ↦ resP_eq_zero_of_stageTime_succ_le j (hc.trans hσ.1))).trans (by norm_num)
  have htail1 : ∀ j u v, stageTime j ≤ u → u ≤ v →
      ‖∫ σ in u..v, oscTerm (resP (j + 1)) ω σ‖ ≤ 60 := fun j u v hju huv ↦
    (norm_integral_four_pieces_le (cont_osc (continuous_resP (j + 1)) ω) hju huv
      (stageTime_lt_midTime1 j).le (midTime1_lt_midTime2 j).le (midTime2_lt_stageTime_succ j).le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun c d hc hcd hd ↦ osc_sub1 j 0 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd hd ↦ osc_sub2 j 1 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd hd ↦ osc_sub3 j 0 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd _ ↦ htail0 (j + 1) c d hc hcd)).trans (by norm_num)
  match k with
  | 0 => exact (htail0 0 s t (by simpa using hs) hst).trans (by norm_num)
  | 1 => exact (htail1 0 s t (by simpa using hs) hst).trans (by norm_num)
  | n + 2 =>
    refine (norm_integral_four_pieces_le (cont_osc (continuous_resP (n + 2)) ω) hs hst
      ((stageTime_nonneg n).trans (stageTime_lt_midTime1 n).le)
      (midTime1_lt_midTime2 n).le (midTime2_lt_stageTime_succ n).le
      (le_refl 0) (by norm_num) zero_le_two (by norm_num)
      (fun c d _ hcd hd ↦ norm_osc_zero hcd fun σ hσ ↦ by
        rw [resP_add_two_def, ite_eq_left (hσ.2.trans hd)])
      (fun c d hc hcd hd ↦ osc_sub2 n 0 hω hc hcd hd fun _ _ ↦ rfl)
      (fun c d hc hcd hd ↦ norm_osc_const (by norm_num) hω hcd
        fun σ hσ ↦ resP_add_two_eq_on_substep3 n ⟨hc.trans hσ.1, hσ.2.trans hd⟩)
      (fun c d hc hcd _ ↦ htail1 (n + 1) c d hc hcd)).trans (by norm_num)

/-- Uniform oscillatory integral bound for `resA`: there exists an absolute constant `C > 0`
bounding `‖∫ σ in s..t, resA m σ * exp (-I * ω * σ)‖ ≤ C` uniformly over all `m : Fin 2 → ℤ`,
`ω : ℤ` (`ω ≠ 0`), and `0 ≤ s ≤ t`. -/
theorem exists_norm_integral_resA_exp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : Fin 2 → ℤ) (ω : ℤ), ω ≠ 0 →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t →
        ‖∫ σ in s..t, resA m σ * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))‖ ≤ C := by
  refine ⟨74, by norm_num, fun m ω hω s t hs hst ↦ ?_⟩
  rcases resA_trichotomy m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | hm
  · simpa [oscTerm, resA_resM] using norm_integral_resP_exp_le k hω hs hst
  · simpa [oscTerm, resA_resM_sub_resL] using
      (norm_integral_resS_exp_le k hω hs hst).trans (by norm_num : (40 : ℝ) ≤ 74)
  · simp [resA_eq_zero_of_notMem hm]

/-- Integration-by-parts oscillatory forcing bound for `resA m σ * (potR k σ : ℂ)`. -/
theorem exists_norm_integral_resA_mul_potR_exp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (k N : ℕ) (m : Fin 2 → ℤ) (ω : ℤ), ω ≠ 0 →
      ∀ t : ℝ, 0 ≤ t → t ≤ stageTime N →
        ‖∫ σ in t..(stageTime N),
            resA m σ * (potR k σ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))‖ ≤
          C * betaSeq k := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_integral_resA_exp_le
  refine ⟨30 * C₀, by positivity, fun k N m ω hω t ht0 htN ↦ ?_⟩
  let g : ℝ → ℂ := fun τ ↦ resA m τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
  have hg_cont : Continuous g := (continuous_resA m).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  let F : ℝ → ℂ := fun σ ↦ ∫ τ in t..σ, g τ
  have hF_deriv : ∀ σ : ℝ, HasDerivAt F (g σ) σ := fun σ ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t σ)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 σ)) hg_cont.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun σ ↦ (hF_deriv σ).continuousAt
  have hR_cd : ContDiff ℝ 1 (potR k) := contDiff_potR k
  have hprod_deriv : ∀ σ : ℝ, HasDerivAt (fun u ↦ F u * (potR k u : ℂ))
      (g σ * (potR k σ : ℂ) + F σ * (((deriv (potR k) σ : ℝ) : ℂ))) σ := fun σ ↦
    (hF_deriv σ).mul (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt σ
      (hR_cd.differentiable one_ne_zero σ).hasDerivAt)
  have hi1 : IntervalIntegrable (fun σ ↦ g σ * (potR k σ : ℂ)) volume t (stageTime N) :=
    (hg_cont.mul (Complex.continuous_ofReal.comp (continuous_potR k))).intervalIntegrable
      t (stageTime N)
  have hi2 : IntervalIntegrable (fun σ ↦ F σ * (((deriv (potR k) σ : ℝ) : ℂ)))
      volume t (stageTime N) :=
    (hF_cont.mul (Complex.continuous_ofReal.comp
      (hR_cd.continuous_deriv le_rfl))).intervalIntegrable t (stageTime N)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ ↦ hprod_deriv σ) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, potR_stageTime k N, Complex.ofReal_zero, mul_zero,
    show F t = 0 from intervalIntegral.integral_same, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_congr (g := fun σ ↦ g σ * (potR k σ : ℂ)) fun σ _ ↦ by
      dsimp [g]; ring, eq_neg_of_add_eq_zero_left hftc, norm_neg]
  have hdom : IntervalIntegrable (fun σ ↦ C₀ * |deriv (potR k) σ|) volume t (stageTime N) :=
    ((hR_cd.continuous_deriv le_rfl).abs.intervalIntegrable t (stageTime N)).const_mul C₀
  have hpt : ∀ σ ∈ Ioc t (stageTime N),
      ‖F σ * (((deriv (potR k) σ : ℝ) : ℂ))‖ ≤ C₀ * |deriv (potR k) σ| := fun σ hσ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC₀ m ω hω t σ ht0 hσ.1.le) (abs_nonneg _)
  refine (intervalIntegral.norm_integral_le_of_norm_le htN (Eventually.of_forall hpt) hdom).trans ?_
  rw [intervalIntegral.integral_const_mul C₀ _]
  exact (mul_le_mul_of_nonneg_left (integral_abs_deriv_potR_le k htN) hC₀_pos.le).trans_eq (by ring)

/-- Vanishing of the oscillatory forcing integral when `stageTime (k + 1) ≤ s ≤ t`. -/
theorem integral_resA_mul_potR_exp_eq_zero_of_stageTime_le {k : ℕ} {s t : ℝ}
    (hs : stageTime (k + 1) ≤ s) (hst : s ≤ t) (m : Fin 2 → ℤ) (ω : ℤ) :
    (∫ σ in s..t,
        resA m σ * (potR k σ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (σ : ℂ))) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun σ hσ ↦ ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_le hst] at hσ
  rw [potR_eq_zero_of_stageTime_succ_le (hs.trans hσ.1), Complex.ofReal_zero, mul_zero, zero_mul]

/-- Enlarged active-mode finite set covering all nonzero contributions of `resA m σ * potR k σ`. -/
def activeModeFinset (k : ℕ) : Finset (Fin 2 → ℤ) :=
  finsetE resM resL k ∪ (if k = 0 then ∅ else {resM (k - 1) - resL (k - 1)})

/-- Definitional expansion of `activeModeFinset`. -/
theorem activeModeFinset_def (k : ℕ) :
    activeModeFinset k =
      finsetE resM resL k ∪ (if k = 0 then ∅ else {resM (k - 1) - resL (k - 1)}) := rfl

/-- Membership characterization for `activeModeFinset`. -/
@[simp, grind =]
theorem mem_activeModeFinset_iff {k : ℕ} {m : Fin 2 → ℤ} :
    m ∈ activeModeFinset k ↔
      m ∈ finsetE resM resL k ∨ (k ≠ 0 ∧ m = resM (k - 1) - resL (k - 1)) := by
  rw [activeModeFinset_def, Finset.mem_union]; split_ifs with hk0 <;> simp [hk0]

/-- Uniform cardinality bound `(activeModeFinset k).card ≤ 6`. -/
theorem card_activeModeFinset_le (k : ℕ) : (activeModeFinset k).card ≤ 6 := by
  rw [activeModeFinset_def]; refine (Finset.card_union_le _ _).trans ?_
  have hE := card_finsetE_le resM resL k; split_ifs <;> simp <;> omega

/-- Exact active-mode localization: outside `activeModeFinset k`, the product
`resA m σ * (potR k σ : ℂ)` vanishes identically. -/
theorem resA_mul_potR_eq_zero_of_notMem_activeModeFinset {k : ℕ} {m : Fin 2 → ℤ}
    (hm : m ∉ activeModeFinset k) (σ : ℝ) : resA m σ * (potR k σ : ℂ) = 0 := by
  have hzero_of_idx (hidx : stageIdx σ = k) : resA m σ * (potR k σ : ℂ) = 0 := by
    have hnotE : m ∉ finsetE resM resL (stageIdx σ) :=
      hidx.symm ▸ fun hE ↦ hm (mem_activeModeFinset_iff.mpr (Or.inl hE))
    rw [resA_eq_zero_of_notMem_finsetE hnotE, zero_mul]
  by_cases hpot : potR k σ = 0
  · rw [hpot, Complex.ofReal_zero, mul_zero]
  · cases k with
    | zero =>
      have h0 : 0 < σ ∧ σ < stageTime 1 :=
        ⟨by by_contra hle; exact hpot (potR_zero_of_notMem (Or.inl (not_lt.mp hle))),
         by by_contra hge; exact hpot (potR_zero_of_notMem (Or.inr (not_lt.mp hge)))⟩
      exact hzero_of_idx ((stageIdx_eq_iff h0.1.le 0).mpr ⟨by simp [h0.1.le], h0.2⟩)
    | succ n =>
      have hgt1 : midTime1 n < σ := by
        by_contra hle; exact hpot (potR_succ_of_notMem n (Or.inl (not_lt.mp hle)))
      have hlt2 : σ < stageTime (n + 2) := by
        by_contra hge; exact hpot (potR_succ_of_notMem n (Or.inr (not_lt.mp hge)))
      have hσ0 : 0 ≤ σ := (stageTime_nonneg n).trans ((stageTime_lt_midTime1 n).trans hgt1).le
      by_cases hst : stageTime (n + 1) ≤ σ
      · exact hzero_of_idx ((stageIdx_eq_iff hσ0 (n + 1)).mpr ⟨hst, hlt2⟩)
      · have hlt_m2 : σ < midTime2 n := by
          by_contra hm2
          exact hpot (potR_eq_zero_on_substep3 (Nat.succ_ne_self n)
            ⟨not_lt.mp hm2, le_of_not_ge hst⟩)
        have hidx : stageIdx σ = n := (stageIdx_eq_iff hσ0 n).mpr
          ⟨((stageTime_lt_midTime1 n).trans hgt1).le, lt_of_not_ge hst⟩
        by_cases hmE : m ∈ finsetE resM resL n
        · rcases mem_finsetE_iff.mp hmE with rfl | rfl | rfl | rfl | rfl
          · rw [resA_resM, resP_eq_zero_on_substep2 n (by omega) (by omega) ⟨hgt1.le, hlt_m2.le⟩,
              Complex.ofReal_zero, zero_mul]
          · exact (hm (mem_activeModeFinset_iff.mpr (Or.inr ⟨Nat.succ_ne_zero n, rfl⟩))).elim
          all_goals
            exact (hm (mem_activeModeFinset_iff.mpr (Or.inl (by simp [mem_finsetE_iff])))).elim
        · rw [resA_eq_zero_of_notMem_finsetE (hidx ▸ hmE), zero_mul]

/-- Active-mode leakage counterexample: at `σ = midTime1 0 + 1` (the plateau of Substep 2 of
Stage `0`), `resM 0 - resL 0 ∉ finsetE resM resL 1` yet
`resA (resM 0 - resL 0) σ * (potR 1 σ : ℂ) ≠ 0`. -/
theorem resA_mul_potR_one_erratum_witness :
    ∃ σ : ℝ, resM 0 - resL 0 ∉ finsetE resM resL 1 ∧
      resA (resM 0 - resL 0) σ * (potR 1 σ : ℂ) ≠ 0 := by
  refine ⟨midTime1 0 + 1, ?_, ?_⟩
  · rw [mem_finsetE_iff]; push Not
    exact ⟨(resM_ne_resM_sub_resL 1 0).symm, resM_sub_resL_injective.ne (by omega),
      (resM_ne_resM_sub_resL 2 0).symm, resM_sub_resL_injective.ne (by omega),
      (resM_ne_resM_sub_resL 3 0).symm⟩
  · have hlen := two_le_midTime2_sub_midTime1 0
    have hmem : midTime1 0 + 1 ∈ Icc (midTime1 0) (midTime2 0) := ⟨by linarith, by linarith⟩
    have hs0 : resS 0 (midTime1 0 + 1) ≠ 0 := by rw [resS_eq_on_substep2 0 hmem]; positivity
    have hr1 : potR 1 (midTime1 0 + 1) ≠ 0 := by
      rw [potR_succ_eq_on_substep2 0 hmem.2, bumpUnit_eq_plateau le_rfl (by linarith)]
      exact ne_of_gt (mul_pos (by positivity) (betaSeq_pos 1))
    rw [resA_resM_sub_resL]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) (Complex.ofReal_ne_zero.mpr hr1)

end Papers.arxiv_2305_15939
