module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.FreeParameterBounds

/-!
# Behavior of Max Operators in $\Delta$, Lower-Bound Attainment, and Extreme Regimes

This module formalizes Appendix Lemmas 16--23 (`lem:delta-max-operator-0-non-0` through
`lem:pns-all-left-extereme`), their accompanying remarks, the universal minimax attainment
$\min_z \Delta(z) = \max(0, p^T_{11} - p^T_{10})$ across all $N : \mathbb{N}$ and $q_x \in
(0, 1)$, and the repaired/generalized upper-bound extreme-regime inequalities (including
$q_x < 1 - q_x$) in `arXiv:2310.08406v1`.

## Main declarations

- `delta_y0_nonneg_iff` (`lem:delta-max-operator-0-non-0`),
  `delta_y0_thresh_bounds` (`lem:delta-0-max-operator-bounds`), `delta_y0_bounds_remark`
- `delta_succ_nonneg_iff` (`lem:delta-max-operator-i-non-0`),
  `delta_succ_pEi_bounds` (`lem:delta-max-operator-i-non-0-bounds-test`),
  `delta_succ_indivBounds`
- `exists_compatible_delta_all_nonneg_iff` (`lem:max-operator-simul-open-delta`)
- `max_sub_le_deltaOfCond`, `exists_isCompatibleCond_deltaOfCond_eq`
- `pT11_sub_phiSum_of_all_ge_gt`, `pT00_sub_thetaSum_of_all_le_gt` (repaired
  `lem:pns-all-right-extereme` and `lem:pns-all-left-extereme`),
  `pT11_sub_phiSum_of_all_ge_lt`, `pT00_sub_thetaSum_of_all_le_lt`,
  `min_phi_theta_eq_pT00_of_all_ge`, `min_phi_theta_eq_pT11_of_all_le`

## Source correspondence

- `Appendix/appendix_main.tex`: Subsections `Behavior of Max Operators in \Delta` and
  `Behavior of Upper Bound on PNS Under Special Conditions` (L452--596), lower-bound minimax
  proofs (L1052--1129, L1405--1444).

## Formalization notes

- In the remark following `\label{lem:delta-0-max-operator-bounds}` (`Appendix/appendix_main.tex`,
  L506--508, Remark 29), the text states that Lemma 28
  implies $\max(0, z(1, 0) - z(0, 0))$ can be either zero or nonzero over the range of the free
  parameters; similarly, Remark 32 (`Appendix/appendix_main.tex`, L544--546) makes the analogous
  claim for $Y = i$. Exact parameter-compatibility criteria for both remarks are proved in
  `DeltaCompatibility` (`exists_compatible_delta_y0_eq_zero_iff`,
  `exists_compatible_delta_y0_pos_iff`, `exists_compatible_delta_succ_eq_zero_iff`,
  `exists_compatible_delta_succ_pos_iff`).
- In `\label{lem:pns-all-right-extereme}` (L559--576, Lemma 22), the strict inequality
  $p^T_{00} < p^T_{11} - \sum_i \Phi_i$ fails when $p^T_{11} = 1$ (since $p^T_{01} = 1 - p^T_{11}
  = 0$); the true inequality is $\le$, with strictness iff $p^T_{11} < 1$.
- In `\label{lem:pns-all-left-extereme}` (L578--594, Lemma 23), the strict inequality
  $p^T_{00} - \sum_i \Theta_i > p^T_{11}$ fails when $p^T_{11} = 0$; the true inequality is
  $\ge$, with strictness iff $0 < p^T_{11}$.
- In `\label{lem:delta-max-operator-i-non-0}` (L515, Lemma 16/18 numbering context), $Y = 1$ is a
  typographical slip for general $Y = i$ (proved here for all `n : Fin N`).
-/

namespace Papers.arxiv_2310_08406

public section

section DeltaTermLemmas

/-- **Lemma (`lem:delta-max-operator-0-non-0`)**: assuming $q_x < 1$ and $p_{y_0} > 0$, the
$Y = 0$ argument in $\Delta$ is $\ge 0$ iff $\sum_{n=1}^N p_{y_n} z(1, n) \le
p^T_{11} - p^E_{10} p_{y_0}$. -/
theorem delta_y0_nonneg_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq1 : qx < 1) (hpy0 : 0 < py 0) (hz : IsRrefSolution N qx py pT11 pE z) :
    0 ≤ z true 0 - z false 0 ↔
      ∑ n : Fin N, py n.succ * z true n.succ ≤ pT11 - pE 0 * py 0 := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hpos : 0 < (1 - qx) * py 0 := mul_pos h1qx hpy0
  rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt hpy0) hz, le_div_iff₀ hpos, zero_mul,
    sub_nonneg]

/-- **Lemma (`lem:delta-0-max-operator-bounds`)**: for $0 < q_x < 1$, $p_{y_0} \ge 0$, and
$0 \le p^E_{10} \le 1$, the threshold $p^T_{11} - p^E_{10} p_{y_0}$ lies between the weighted-sum
lower bounds and upper bounds of `FreeParamSumBounds`. -/
theorem delta_y0_thresh_bounds {qx py0 pT11 pE0 : ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy0 : 0 ≤ py0) (hpE0 : 0 ≤ pE0 ∧ pE0 ≤ 1) :
    pT11 - pE0 * py0 ≤ pT11 ∧
      pT11 - pE0 * py0 ≤ ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx ∧
      pT11 - py0 ≤ pT11 - pE0 * py0 ∧
      (pT11 * qx - pE0 * py0) / qx ≤ pT11 - pE0 * py0 := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  refine ⟨by nlinarith [hpE0.1], ?_, by nlinarith [hpE0.2], ?_⟩
  · rw [le_div_iff₀ hq0]
    have hdiff : ((1 - qx) * py0 + pT11 * qx - pE0 * py0) - (pT11 - pE0 * py0) * qx =
        (1 - qx) * py0 * (1 - pE0) := by ring
    have hnn : 0 ≤ (1 - qx) * py0 * (1 - pE0) :=
      mul_nonneg (mul_nonneg h1qx.le hpy0) (sub_nonneg.mpr hpE0.2)
    linarith
  · rw [div_le_iff₀ hq0]
    have hdiff : (pT11 - pE0 * py0) * qx - (pT11 * qx - pE0 * py0) =
        (1 - qx) * pE0 * py0 := by ring
    have hnn : 0 ≤ (1 - qx) * pE0 * py0 :=
      mul_nonneg (mul_nonneg h1qx.le hpE0.1) hpy0
    linarith

/-- Interval-containment summary of `lem:delta-0-max-operator-bounds` (Lemma 28): the threshold
$p^T_{11} - p^E_{10} p_{y_0}$ lies in the non-strict weighted-sum interval `[L, U]` of
`FreeParamSumBounds`. This non-strict containment alone does not ensure that
$\max(0, z(1, 0) - z(0, 0))$ attains both zero and nonzero values (Remark 29,
`Appendix/appendix_main.tex` L506--508); for exact feasibility characterizations, see
`exists_compatible_delta_y0_eq_zero_iff` and `exists_compatible_delta_y0_pos_iff` in
`DeltaCompatibility`. -/
theorem delta_y0_bounds_remark {qx py0 pT11 pE0 : ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy0 : 0 ≤ py0) (hpE0 : 0 ≤ pE0 ∧ pE0 ≤ 1) :
    max ((pT11 * qx - pE0 * py0) / qx) (pT11 - py0) ≤ pT11 - pE0 * py0 ∧
      pT11 - pE0 * py0 ≤ min (((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx) pT11 := by
  rcases delta_y0_thresh_bounds (pT11 := pT11) hq0 hq1 hpy0 hpE0 with ⟨h1, h2, h3, h4⟩
  exact ⟨max_le h4 h3, le_min h2 h1⟩

/-- **Lemma (`lem:delta-max-operator-i-non-0`)**: assuming $q_x < 1$, the $Y = n + 1$ argument in
$\Delta$ is $\ge 0$ iff $p^E_{1, n+1} \le z(1, n + 1)$ (generalized from the $Y = 1$ typo in the
source statement). -/
theorem delta_succ_nonneg_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq1 : qx < 1) (hz : IsRrefSolution N qx py pT11 pE z) (n : Fin N) :
    0 ≤ z true n.succ - z false n.succ ↔ pE n.succ ≤ z true n.succ := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  rw [delta_succ_eq_freeParam (ne_of_gt h1qx) hz n, le_div_iff₀ h1qx, zero_mul, sub_nonneg]

/-- **Lemma (`lem:delta-max-operator-i-non-0-bounds-test`)**: for $0 < q_x < 1$ and
$0 \le p^E_{1i} \le 1$, the four endpoint comparisons around $p^E_{1i}$ hold. -/
theorem delta_succ_pEi_bounds {qx pEi : ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpEi : 0 ≤ pEi ∧ pEi ≤ 1) :
    pEi ≤ 1 ∧ pEi ≤ pEi / qx ∧ 0 ≤ pEi ∧ (pEi - (1 - qx)) / qx ≤ pEi := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  refine ⟨hpEi.2, (le_div_iff₀ hq0).mpr (by nlinarith [hpEi.1]), hpEi.1, ?_⟩
  rw [div_le_iff₀ hq0]
  nlinarith [hpEi.2]

/-- Individual-feasibility containment following `lem:delta-max-operator-i-non-0-bounds-test`:
$p^E_{1i}$ always satisfies `FreeParamIndivBounds qx pEi pEi`. For exact compatibility conditions
across `IsCompatibleCond` (Remark 32, `Appendix/appendix_main.tex` L544--546), see
`exists_compatible_delta_succ_eq_zero_iff` and `exists_compatible_delta_succ_pos_iff` in
`DeltaCompatibility`. -/
theorem delta_succ_indivBounds {qx pEi : ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpEi : 0 ≤ pEi ∧ pEi ≤ 1) :
    FreeParamIndivBounds qx pEi pEi := by
  rw [freeParamIndivBounds_iff]
  rcases delta_succ_pEi_bounds hq0 hq1 hpEi with ⟨h1, h2, h3, h4⟩
  exact ⟨max_le h3 h4, le_min h1 h2⟩

end DeltaTermLemmas

section DeltaMinimaxAndSimultaneousOpen

private lemma convex_interp_exists_delta {N : ℕ} (py : Fin (N + 1) → ℝ)
    (l u : Fin N → ℝ) (hl : ∀ n, l n ≤ u n)
    (T : ℝ) (hTl : ∑ n : Fin N, py n.succ * l n ≤ T)
    (hTu : T ≤ ∑ n : Fin N, py n.succ * u n) :
    ∃ w : Fin N → ℝ, (∀ n, l n ≤ w n ∧ w n ≤ u n) ∧
      (∑ n : Fin N, py n.succ * w n = T) := by
  set Sl : ℝ := ∑ n : Fin N, py n.succ * l n
  set Su : ℝ := ∑ n : Fin N, py n.succ * u n
  by_cases heq : Sl = Su
  · refine ⟨l, fun n ↦ ⟨le_rfl, hl n⟩, ?_⟩
    exact (le_antisymm (hTu.trans heq.symm.le) hTl).symm
  · have hlt : Sl < Su := lt_of_le_of_ne (hTl.trans hTu) heq
    have hden : 0 < Su - Sl := sub_pos.mpr hlt
    set t : ℝ := (T - Sl) / (Su - Sl)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hTl) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨fun n ↦ (1 - t) * l n + t * u n, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hl n]
    · nlinarith [hl n]
    · calc ∑ n : Fin N, py n.succ * ((1 - t) * l n + t * u n)
          = (1 - t) * Sl + t * Su := by
              dsimp only [Sl, Su]
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ = Sl + t * (Su - Sl) := by ring
        _ = T := by
              rw [show t * (Su - Sl) = T - Sl from div_mul_cancel₀ _ (ne_of_gt hden)]
              ring

/-- Universal lower bound for $\Delta(z)$: $\max(0, p^T_{11} - p^T_{10}) \le \Delta(z)$ for any
compatible conditional distribution $z$ and nonnegative weights $p_{y_i} \ge 0$. -/
theorem max_sub_le_deltaOfCond {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hpy : ∀ i, 0 ≤ py i) (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    max 0 (pT11 - pT10) ≤ deltaOfCond N py z := by
  refine max_le (deltaOfCond_nonneg hpy z) ?_
  rw [isCompatibleCond_iff] at hz
  rw [deltaOfCond_def, ← hz.2.2.1, ← hz.2.1, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (hpy i)

/-- **Lemma (`lem:max-operator-simul-open-delta`)**: given $0 < q_x < 1$, positive weights
$p_{y_i} > 0$, and at least one compatible distribution $z_0$, there exists a compatible $z$ for
which all $\Delta$ differences $z(1, i) - z(0, i)$ are simultaneously $\ge 0$ iff
$p^T_{11} - p^T_{10} \ge 0$. -/
theorem exists_compatible_delta_all_nonneg_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) :
    (∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      ∀ i : Fin (N + 1), 0 ≤ z true i - z false i) ↔
      0 ≤ pT11 - pT10 := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hcompat := compatibility_identity hz₀
  constructor
  · rintro ⟨z, hz, hnn⟩
    rw [isCompatibleCond_iff] at hz
    have heq : ∑ i : Fin (N + 1), py i * (z true i - z false i) = pT11 - pT10 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hz.2.2.1, hz.2.1]
    rw [← heq]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpy i).le (hnn i)
  · intro hdiff_nn
    have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
    rw [freeParamValid_iff, freeParamSumBounds_iff] at hv₀
    rw [isCompatibleCond_iff] at hz₀
    have hz01 := hz₀.1
    have hpE_01 : ∀ i, 0 ≤ pE i ∧ pE i ≤ 1 := fun i ↦ by
      have hE := hz₀.2.2.2 i
      exact ⟨by nlinarith [(hz01 true i).1, (hz01 false i).1],
        by nlinarith [(hz01 true i).2, (hz01 false i).2]⟩
    let wE : Fin N → ℝ := fun n ↦ pE n.succ
    let w₀ : Fin N → ℝ := fun n ↦ z₀ true n.succ
    let wp : Fin N → ℝ := fun n ↦ max (w₀ n) (wE n)
    have hwp_ge : ∀ n, wE n ≤ wp n := fun n ↦ le_max_right _ _
    have hwp_indiv : ∀ n, FreeParamIndivBounds qx (pE n.succ) (wp n) := fun n ↦ by
      have h0 := hv₀.2 n
      have hE := delta_succ_indivBounds hq0 hq1 (hpE_01 n.succ)
      rw [freeParamIndivBounds_iff] at h0 hE ⊢
      exact ⟨hE.1.trans (le_max_right _ _), max_le h0.2 hE.2⟩
    let WE : ℝ := ∑ n : Fin N, py n.succ * wE n
    let Wp : ℝ := ∑ n : Fin N, py n.succ * wp n
    let W0 : ℝ := ∑ n : Fin N, py n.succ * w₀ n
    let L : ℝ := max ((pT11 * qx - pE 0 * py 0) / qx) (pT11 - py 0)
    let U : ℝ := min (((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx) pT11
    have hW0_Wp : W0 ≤ Wp :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (le_max_left _ _) (hpy n.succ).le
    have hWE_Wp : WE ≤ Wp :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hwp_ge n) (hpy n.succ).le
    have hL_Wp : L ≤ Wp := hv₀.1.1.trans hW0_Wp
    have hWE_cap : WE ≤ pT11 - pE 0 * py 0 := by
      have hcompat_succ : py 0 * pE 0 + WE = pT11 * qx + pT10 * (1 - qx) := by
        simpa [WE, wE, Fin.sum_univ_succ] using hcompat.symm
      have hdiff : (pT11 - pE 0 * py 0) - WE = (1 - qx) * (pT11 - pT10) := by linarith
      have hnn : 0 ≤ (1 - qx) * (pT11 - pT10) := mul_nonneg h1qx.le hdiff_nn
      linarith
    have hcap_bounds := delta_y0_bounds_remark (pT11 := pT11) hq0 hq1 (hpy 0).le (hpE_01 0)
    set T : ℝ := max L WE
    have hT_ge : WE ≤ T := le_max_right _ _
    have hT_le : T ≤ Wp := max_le hL_Wp hWE_Wp
    rcases convex_interp_exists_delta py wE wp hwp_ge T hT_ge hT_le with ⟨w, hw_lu, hw_sum⟩
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨by rw [hw_sum]; exact le_max_left _ _,
          by rw [hw_sum]; exact (max_le hcap_bounds.1 hWE_cap).trans hcap_bounds.2⟩, fun n ↦ ?_⟩
      have hE := delta_succ_indivBounds hq0 hq1 (hpE_01 n.succ)
      have hp := hwp_indiv n
      rw [freeParamIndivBounds_iff] at hE hp ⊢
      exact ⟨hE.1.trans (hw_lu n).1, (hw_lu n).2.trans hp.2⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun n ↦ ?_) i
    · exact (delta_y0_nonneg_iff hq1 (hpy 0) hr).mpr (by
        simp only [condOfFreeParam_true_succ]
        rw [hw_sum]; exact max_le hcap_bounds.1 hWE_cap)
    · exact (delta_succ_nonneg_iff hq1 hr n).mpr (by
        simp only [condOfFreeParam_true_succ]; exact (hw_lu n).1)

/-- Exact minimax attainment for $\Delta(z)$ across all $N : \mathbb{N}$ and $q_x \in (0, 1)$
whenever at least one compatible conditional distribution $z_0$ exists. -/
theorem exists_isCompatibleCond_deltaOfCond_eq {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z₀ : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 < py i)
    (hz₀ : IsCompatibleCond N qx py pT10 pT11 pE z₀) :
    ∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      deltaOfCond N py z = max 0 (pT11 - pT10) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hcompat := compatibility_identity hz₀
  by_cases hdiff : 0 ≤ pT11 - pT10
  · rcases (exists_compatible_delta_all_nonneg_iff hq0 hq1 hpy hz₀).mpr hdiff with ⟨z, hz, hnn⟩
    refine ⟨z, hz, ?_⟩
    rw [max_eq_right hdiff, deltaOfCond_def]
    have hsum_eq : ∑ i : Fin (N + 1), py i * max 0 (z true i - z false i) =
        ∑ i : Fin (N + 1), py i * (z true i - z false i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [max_eq_right (hnn i)]
    rw [hsum_eq]
    rw [isCompatibleCond_iff] at hz
    simp_rw [mul_sub, Finset.sum_sub_distrib, hz.2.2.1, hz.2.1]
  · push Not at hdiff
    have hv₀ := freeParamValid_of_isCompatibleCond hq0 hq1 (hpy 0) hz₀
    rw [freeParamValid_iff, freeParamSumBounds_iff] at hv₀
    rw [isCompatibleCond_iff] at hz₀
    have hz01 := hz₀.1
    have hpE_01 : ∀ i, 0 ≤ pE i ∧ pE i ≤ 1 := fun i ↦ by
      have hE := hz₀.2.2.2 i
      exact ⟨by nlinarith [(hz01 true i).1, (hz01 false i).1],
        by nlinarith [(hz01 true i).2, (hz01 false i).2]⟩
    let wE : Fin N → ℝ := fun n ↦ pE n.succ
    let w₀ : Fin N → ℝ := fun n ↦ z₀ true n.succ
    let wm : Fin N → ℝ := fun n ↦ min (w₀ n) (wE n)
    have hwm_le : ∀ n, wm n ≤ wE n := fun n ↦ min_le_right _ _
    have hwm_indiv : ∀ n, FreeParamIndivBounds qx (pE n.succ) (wm n) := fun n ↦ by
      have h0 := hv₀.2 n
      have hE := delta_succ_indivBounds hq0 hq1 (hpE_01 n.succ)
      rw [freeParamIndivBounds_iff] at h0 hE ⊢
      exact ⟨le_min h0.1 hE.1, (min_le_left _ _).trans h0.2⟩
    let WE : ℝ := ∑ n : Fin N, py n.succ * wE n
    let Wm : ℝ := ∑ n : Fin N, py n.succ * wm n
    let W0 : ℝ := ∑ n : Fin N, py n.succ * w₀ n
    let U : ℝ := min (((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx) pT11
    have hWm_W0 : Wm ≤ W0 :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hpy n.succ).le
    have hWm_WE : Wm ≤ WE :=
      Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hwm_le n) (hpy n.succ).le
    have hWm_U : Wm ≤ U := hWm_W0.trans hv₀.1.2
    have hcap_lt_WE : pT11 - pE 0 * py 0 < WE := by
      have hcompat_succ : py 0 * pE 0 + WE = pT11 * qx + pT10 * (1 - qx) := by
        simpa [WE, wE, Fin.sum_univ_succ] using hcompat.symm
      have hpos : 0 < (1 - qx) * (pT10 - pT11) := mul_pos h1qx (sub_pos.mpr (by linarith))
      linarith
    have hcap_bounds := delta_y0_bounds_remark (pT11 := pT11) hq0 hq1 (hpy 0).le (hpE_01 0)
    set T : ℝ := max Wm (pT11 - pE 0 * py 0)
    have hT_ge : Wm ≤ T := le_max_left _ _
    have hT_le : T ≤ WE := max_le hWm_WE hcap_lt_WE.le
    rcases convex_interp_exists_delta py wm wE hwm_le T hT_ge hT_le with ⟨w, hw_lu, hw_sum⟩
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨by rw [hw_sum]; exact hcap_bounds.1.trans (le_max_right _ _),
          by rw [hw_sum]; exact max_le hWm_U hcap_bounds.2⟩, fun n ↦ ?_⟩
      have hE := delta_succ_indivBounds hq0 hq1 (hpE_01 n.succ)
      have hm := hwm_indiv n
      rw [freeParamIndivBounds_iff] at hE hm ⊢
      exact ⟨hm.1.trans (hw_lu n).1, (hw_lu n).2.trans hE.2⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, ?_⟩
    rw [max_eq_left hdiff.le, deltaOfCond_def, Fin.sum_univ_succ]
    have h0 : condOfFreeParam N qx py pT11 pE w true 0 -
        condOfFreeParam N qx py pT11 pE w false 0 ≤ 0 := by
      rw [delta_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt (hpy 0)) hr]
      simp only [condOfFreeParam_true_succ]
      rw [hw_sum]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_max_right _ _))
        (mul_pos h1qx (hpy 0)).le
    have hsucc (n : Fin N) : condOfFreeParam N qx py pT11 pE w true n.succ -
        condOfFreeParam N qx py pT11 pE w false n.succ ≤ 0 := by
      rw [delta_succ_eq_freeParam (ne_of_gt h1qx) hr n]
      simp only [condOfFreeParam_true_succ]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw_lu n).2) h1qx.le
    simp only [max_eq_left h0, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun n _ ↦ by rw [max_eq_left (hsucc n), mul_zero]

end DeltaMinimaxAndSimultaneousOpen

section ExtremeUpperBoundRegimes

/-- Exact identity and repaired inequality for **Lemma (`lem:pns-all-right-extereme`)**:
when $q_x > 1 - q_x$, $0 < q_x < 1$, $\sum p_{y_i} = 1$, compatibility holds, and
$p^E_{1i} \ge q_x$ for all $i$, we have
$p^T_{11} - \sum_i \Phi_i = (1 - p^T_{11})\bigl(\frac{q_x}{1 - q_x} - 1\bigr) + (1 - p^T_{10})$.
Hence $p^T_{00} \le p^T_{11} - \sum_i \Phi_i$ whenever $p^T_{11} \le 1$, with strictness iff
$p^T_{11} < 1$ (repairing the TeX strict inequality that fails at $p^T_{11} = 1$). -/
theorem pT11_sub_phiSum_of_all_ge_gt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpE : ∀ i : Fin (N + 1), qx ≤ pE i) :
    pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) =
      (1 - pT11) * (qx / (1 - qx) - 1) + (1 - pT10) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hM : max (1 - qx) qx = qx := max_eq_right hq_gt.le
  have hm : min (1 - qx) qx = 1 - qx := min_eq_left hq_gt.le
  have hphi : ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) =
      (∑ i : Fin (N + 1), py i * pE i - qx) / (1 - qx) := by
    have ht (i : Fin (N + 1)) :
        phiTerm qx (py i) (pE i) = (py i * pE i - py i * qx) / (1 - qx) := by
      rw [phiTerm_eq_max, hM, hm, max_eq_right (sub_nonneg.mpr (hpE i))]
      ring
    simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_py, one_mul]
  rw [hphi, ← hcompat]
  field_simp [ne_of_gt h1qx]
  ring

/-- Repaired inequality and strictness iff for `lem:pns-all-right-extereme`: under $q_x > 1 - q_x$,
$p^T_{11} \le 1$, and $\forall i,\, q_x \le p^E_{1i}$, we have
$1 - p^T_{10} \le p^T_{11} - \sum_i \Phi_i$, with strict inequality iff $p^T_{11} < 1$. -/
theorem pT00_le_pT11_sub_phiSum_of_all_ge_gt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpE : ∀ i : Fin (N + 1), qx ≤ pE i) :
    (pT11 ≤ 1 → 1 - pT10 ≤ pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i)) ∧
      (1 - pT10 < pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) ↔ pT11 < 1) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hpos_slope : 0 < qx / (1 - qx) - 1 := by
    rw [sub_pos, one_lt_div h1qx]; exact hq_gt
  rw [pT11_sub_phiSum_of_all_ge_gt hq_gt hq1 hsum_py hcompat hpE]
  constructor
  · intro hpT11
    have := mul_nonneg (sub_nonneg.mpr hpT11) hpos_slope.le
    linarith
  · constructor
    · intro hlt
      have hmul : 0 < (1 - pT11) * (qx / (1 - qx) - 1) := by linarith
      have h1 : 0 < 1 - pT11 := pos_of_mul_pos_left hmul hpos_slope.le
      linarith
    · intro hpT11
      have hmul := mul_pos (sub_pos.mpr hpT11) hpos_slope
      linarith

/-- Exact identity and repaired inequality for **Lemma (`lem:pns-all-left-extereme`)**:
when $q_x > 1 - q_x$, $0 < q_x < 1$, $\sum p_{y_i} = 1$, compatibility holds, and
$p^E_{1i} \le 1 - q_x$ for all $i$, we have
$p^T_{00} - \sum_i \Theta_i = p^T_{11} q_x / (1 - q_x)$.
Hence $p^T_{11} \le p^T_{00} - \sum_i \Theta_i$ whenever $0 \le p^T_{11}$, with strictness iff
$0 < p^T_{11}$ (repairing the TeX strict inequality that fails at $p^T_{11} = 0$). -/
theorem pT00_sub_thetaSum_of_all_le_gt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpE : ∀ i : Fin (N + 1), pE i ≤ 1 - qx) :
    (1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) = pT11 * qx / (1 - qx) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hm : min (1 - qx) qx = 1 - qx := min_eq_left hq_gt.le
  have htheta : ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) =
      ((1 - qx) - ∑ i : Fin (N + 1), py i * pE i) / (1 - qx) := by
    have ht (i : Fin (N + 1)) :
        thetaTerm qx (py i) (pE i) = (py i * (1 - qx) - py i * pE i) / (1 - qx) := by
      rw [thetaTerm_eq_max, hm, max_eq_right (sub_nonneg.mpr (hpE i))]
      ring
    simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_py, one_mul]
  rw [htheta, ← hcompat]
  field_simp [ne_of_gt h1qx]
  ring

/-- Repaired inequality and strictness iff for `lem:pns-all-left-extereme`: under $q_x > 1 - q_x$,
$\forall i,\, p^E_{1i} \le 1 - q_x$, we have $0 \le p^T_{11} \implies p^T_{11} \le p^T_{00} -
\sum_i \Theta_i$, with strict inequality iff $0 < p^T_{11}$. -/
theorem pT11_le_pT00_sub_thetaSum_of_all_le_gt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpE : ∀ i : Fin (N + 1), pE i ≤ 1 - qx) :
    (0 ≤ pT11 → pT11 ≤ (1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) ∧
      (pT11 < (1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) ↔ 0 < pT11) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hratio : 1 < qx / (1 - qx) := (one_lt_div h1qx).mpr hq_gt
  rw [pT00_sub_thetaSum_of_all_le_gt hq_gt hq1 hsum_py hcompat hpE]
  have hdiff : pT11 * qx / (1 - qx) - pT11 = pT11 * (qx / (1 - qx) - 1) := by
    field_simp [ne_of_gt h1qx]
  constructor
  · intro hpT11
    have hnn := mul_nonneg hpT11 (sub_pos.mpr hratio).le
    linarith
  · constructor
    · intro hlt
      have hpos : 0 < pT11 * (qx / (1 - qx) - 1) := by linarith
      exact pos_of_mul_pos_left hpos (sub_pos.mpr hratio).le
    · intro hpT11
      have hpos := mul_pos hpT11 (sub_pos.mpr hratio)
      linarith

/-- Symmetric `qx < 1 - qx` right-extreme identity (`Appendix/appendix_main.tex`, L596): when
$q_x < 1 - q_x$ and $\forall i,\, 1 - q_x \le p^E_{1i}$, we have
$p^T_{11} - \sum_i \Phi_i = (1 - p^T_{10}) (1 - q_x) / q_x \ge 1 - p^T_{10}$ (for $p^T_{10} \le 1$,
strict iff $p^T_{10} < 1$). -/
theorem pT11_sub_phiSum_of_all_ge_lt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_lt : qx < 1 - qx) (hq0 : 0 < qx) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpE : ∀ i : Fin (N + 1), 1 - qx ≤ pE i) :
    pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) = (1 - pT10) * (1 - qx) / qx := by
  have hM : max (1 - qx) qx = 1 - qx := max_eq_left hq_lt.le
  have hm : min (1 - qx) qx = qx := min_eq_right hq_lt.le
  have hphi : ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) =
      (∑ i : Fin (N + 1), py i * pE i - (1 - qx)) / qx := by
    have ht (i : Fin (N + 1)) :
        phiTerm qx (py i) (pE i) = (py i * pE i - py i * (1 - qx)) / qx := by
      rw [phiTerm_eq_max, hM, hm, max_eq_right (sub_nonneg.mpr (hpE i))]
      ring
    simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_py, one_mul]
  rw [hphi, ← hcompat]
  field_simp [ne_of_gt hq0]
  ring

/-- Symmetric `qx < 1 - qx` left-extreme identity (`Appendix/appendix_main.tex`, L596): when
$q_x < 1 - q_x$ and $\forall i,\, p^E_{1i} \le q_x$, we have
$p^T_{00} - \sum_i \Theta_i = p^T_{11} + p^T_{10} ((1 - q_x) / q_x - 1) \ge p^T_{11}$ (for
$0 \le p^T_{10}$, strict iff $0 < p^T_{10}$). -/
theorem pT00_sub_thetaSum_of_all_le_lt {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_lt : qx < 1 - qx) (hq0 : 0 < qx) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpE : ∀ i : Fin (N + 1), pE i ≤ qx) :
    (1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) =
      pT11 + pT10 * ((1 - qx) / qx - 1) := by
  have hm : min (1 - qx) qx = qx := min_eq_right hq_lt.le
  have htheta : ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) =
      (qx - ∑ i : Fin (N + 1), py i * pE i) / qx := by
    have ht (i : Fin (N + 1)) :
        thetaTerm qx (py i) (pE i) = (py i * qx - py i * pE i) / qx := by
      rw [thetaTerm_eq_max, hm, max_eq_right (sub_nonneg.mpr (hpE i))]
      ring
    simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_py, one_mul]
  rw [htheta, ← hcompat]
  field_simp [ne_of_gt hq0]
  ring

/-- Universal collapse in the right-extreme regime for all $q_x \in (0, 1)$: if
$\forall i,\, \max(1 - q_x, q_x) \le p^E_{1i}$ and $p^T_{10}, p^T_{11} \le 1$, then
$\min(p^T_{11} - \sum_i \Phi_i, p^T_{00} - \sum_i \Theta_i) = p^T_{00}$. -/
theorem min_phi_theta_eq_pT00_of_all_ge {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpT10 : pT10 ≤ 1) (hpT11 : pT11 ≤ 1)
    (hpE : ∀ i : Fin (N + 1), max (1 - qx) qx ≤ pE i) :
    min (pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
        ((1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) =
      1 - pT10 := by
  have htheta0 : ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ thetaTerm_eq_zero_of_le
      ((min_le_max (a := 1 - qx) (b := qx)).trans (hpE i))
  rw [htheta0, sub_zero]
  refine min_eq_right ?_
  rcases lt_trichotomy (1 - qx) qx with hgt | heq | hlt
  · exact (pT00_le_pT11_sub_phiSum_of_all_ge_gt hgt hq1 hsum_py hcompat
      (fun i ↦ (le_max_right _ _).trans (hpE i))).1 hpT11
  · have hq_half : qx = 1 / 2 := by linarith
    have hpE' : ∀ i, 1 / 2 ≤ pE i := fun i ↦ by
      have := hpE i; rw [hq_half] at this; exact (le_max_right _ _).trans this
    have hphi : ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) =
        (∑ i, py i * pE i - 1 / 2) / (1 / 2) := by
      have ht (i : Fin (N + 1)) :
          phiTerm qx (py i) (pE i) = (py i * pE i - py i * (1 / 2)) / (1 / 2) := by
        rw [phiTerm_eq_max, hq_half]
        have hM : max (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2 := by norm_num
        have hm : min (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2 := by norm_num
        rw [hM, hm, max_eq_right (sub_nonneg.mpr (hpE' i))]
        ring
      simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_py, one_mul]
    rw [hphi, ← hcompat, hq_half]
    linarith
  · rw [pT11_sub_phiSum_of_all_ge_lt hlt hq0 hsum_py hcompat
      (fun i ↦ (le_max_left _ _).trans (hpE i))]
    have hratio : 1 < (1 - qx) / qx := (one_lt_div hq0).mpr hlt
    have hnn := mul_nonneg (sub_nonneg.mpr hpT10) (sub_pos.mpr hratio).le
    have hdiff : (1 - pT10) * (1 - qx) / qx - (1 - pT10) =
        (1 - pT10) * ((1 - qx) / qx - 1) := by
      field_simp [ne_of_gt hq0]
    linarith

/-- Universal collapse in the left-extreme regime for all $q_x \in (0, 1)$: if
$\forall i,\, p^E_{1i} \le \min(1 - q_x, q_x)$ and $0 \le p^T_{10}, p^T_{11}$, then
$\min(p^T_{11} - \sum_i \Phi_i, p^T_{00} - \sum_i \Theta_i) = p^T_{11}$. -/
theorem min_phi_theta_eq_pT11_of_all_le {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i)
    (hpT10 : 0 ≤ pT10) (hpT11 : 0 ≤ pT11)
    (hpE : ∀ i : Fin (N + 1), pE i ≤ min (1 - qx) qx) :
    min (pT11 - ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
        ((1 - pT10) - ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) =
      pT11 := by
  have hphi0 : ∑ i : Fin (N + 1), phiTerm qx (py i) (pE i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ phiTerm_eq_zero_of_le
      ((hpE i).trans (min_le_max (a := 1 - qx) (b := qx)))
  rw [hphi0, sub_zero]
  refine min_eq_left ?_
  rcases lt_trichotomy (1 - qx) qx with hgt | heq | hlt
  · exact (pT11_le_pT00_sub_thetaSum_of_all_le_gt hgt hq1 hsum_py hcompat
      (fun i ↦ (hpE i).trans (min_le_left _ _))).1 hpT11
  · have hq_half : qx = 1 / 2 := by linarith
    have hpE' : ∀ i, pE i ≤ 1 / 2 := fun i ↦ by
      have := hpE i; rw [hq_half] at this; exact this.trans (by norm_num)
    have htheta : ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i) =
        (1 / 2 - ∑ i, py i * pE i) / (1 / 2) := by
      have ht (i : Fin (N + 1)) :
          thetaTerm qx (py i) (pE i) = (py i * (1 / 2) - py i * pE i) / (1 / 2) := by
        rw [thetaTerm_eq_max, hq_half]
        have hm : min (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2 := by norm_num
        rw [hm, max_eq_right (sub_nonneg.mpr (hpE' i))]
        ring
      simp_rw [ht, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_py, one_mul]
    rw [htheta, ← hcompat, hq_half]
    linarith
  · rw [pT00_sub_thetaSum_of_all_le_lt hlt hq0 hsum_py hcompat
      (fun i ↦ (hpE i).trans (min_le_right _ _))]
    have hratio : 1 < (1 - qx) / qx := (one_lt_div hq0).mpr hlt
    have hnn := mul_nonneg hpT10 (sub_pos.mpr hratio).le
    linarith

end ExtremeUpperBoundRegimes

end

end Papers.arxiv_2310_08406
