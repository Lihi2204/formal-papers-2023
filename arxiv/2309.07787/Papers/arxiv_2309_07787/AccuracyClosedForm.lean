module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
"Optimal inexactness schedules for Tunable Oracle based Methods", arXiv:2309.07787 (v1),
https://arxiv.org/abs/2309.07787v1. Original paper copyright (c) 2023 Guillaume Van Dessel,
François Glineur, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2309_07787.GeneralSchedule

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed-Form Unclamped Power and Logarithmic Accuracy Schedules and Asymptotics

Clamped KKT characterization, closed-form unclamped accuracy schedules for the power/logarithmic
oracle cost family $h_r$ ($r \ge 0$), $r \to 0^+$ and $r \to +\infty$ asymptotics, and quadratic-
growth $O((k + 1)^{-1})$ decay bounds under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_07787.isOptimalAccuracySchedule_of_clamped_powerOracleCost`,
  `Papers.arxiv_2309_07787.eq_clamped_of_isOptimalAccuracySchedule_powerOracleCost_of_mem_Ioo`:
  clamped KKT sufficiency and interior-anchor necessity for `powerOracleCost r` ($r \ge 0$).
* `Papers.arxiv_2309_07787.unclampedAccuracySchedule`,
  `Papers.arxiv_2309_07787.unclampedLogAccuracySchedule`,
  `Papers.arxiv_2309_07787.unclampedLogAccuracySchedule_eq_exp`: closed-form unclamped
  schedules for $r > 0$ and $r = 0$.
* `Papers.arxiv_2309_07787.oracleBudget_unclampedAccuracySchedule`,
  `Papers.arxiv_2309_07787.isOptimalAccuracySchedule_unclampedAccuracySchedule`,
  `Papers.arxiv_2309_07787.isOptimalAccuracySchedule_unclampedAccuracySchedule_iff`,
  `Papers.arxiv_2309_07787.oracleBudget_unclampedLogAccuracySchedule`,
  `Papers.arxiv_2309_07787.isOptimalAccuracySchedule_unclampedLogAccuracySchedule`,
  `Papers.arxiv_2309_07787.isOptimalAccuracySchedule_unclampedLogAccuracySchedule_iff`:
  budget satisfaction and box-feasibility optimality characterizations.
* `Papers.arxiv_2309_07787.tendsto_unclampedAccuracySchedule_atTop`,
  `Papers.arxiv_2309_07787.tendsto_unclampedAccuracySchedule_nhdsWithin_zero`,
  `Papers.arxiv_2309_07787.iAFB_unclampedAccuracySchedule_le`: $r \to +\infty$ and $r \to 0^+$
  asymptotics and quadratic-growth decay bound.

## Source correspondence

* Section 3.2.2 (`TOM.tex`, lines 460–480, `arXiv:2309.07787v1`):
  `\label{corollary_h_r_simp}`, `\label{illustration_example_bis_contd}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Clamped KKT Characterization and Unclamped Closed-Form Schedules -/

private lemma isTunableOracleCost_powerOracleCost {N : ℕ} {b : Fin N → ℝ} {r l u : ℝ}
    (hb : CoordLt 0 b) (hr : 0 ≤ r) (hl : 0 < l) (hr0 : r = 0 → u ≤ 1) :
    IsTunableOracleCost b (powerOracleCost r) (Set.Icc l u) :=
  (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ isTunableOracleCost_powerOracleCost_zero hb hl (hr0 h.symm))
    fun h ↦ isTunableOracleCost_powerOracleCost_pos hb h hl
private lemma differentiableAt_powerOracleCost {r x : ℝ} (hr : 0 ≤ r) (hx : 0 < x) :
    DifferentiableAt ℝ (powerOracleCost r) x :=
  (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ (hasDerivAt_powerOracleCost_zero hx).differentiableAt)
    fun h ↦ (hasDerivAt_powerOracleCost_pos h hx).differentiableAt
private lemma convexOn_powerOracleCost {r l u : ℝ} (hr : 0 ≤ r) (hl : 0 < l) :
    ConvexOn ℝ (Set.Icc l u) (powerOracleCost r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Icc l u)
      (contDiffOn_powerOracleCost_zero hl).continuousOn ?_).convexOn
    rw [interior_Icc]; intro x hx y hy hxy
    rw [deriv_powerOracleCost_zero (lt_trans hl hx.1),
      deriv_powerOracleCost_zero (lt_trans hl hy.1), neg_lt_neg_iff]
    exact inv_strictAnti₀ (lt_trans hl hx.1) hxy
  · exact (isTunableOracleCost_powerOracleCost_pos (b := fun _ : Fin 0 ↦ (1 : ℝ))
      (coordLt_iff.mpr fun k ↦ Fin.elim0 k) hr_pos hl).convexOn_Icc

private lemma stationarity_powerOracleCost_eq {ak bk r lamHat x : ℝ} (ha : 0 < ak) (hb : 0 < bk)
    (hr : 0 ≤ r) (hlam : 0 < lamHat) (hx : 0 < x) :
    ak + (if r = 0 then lamHat else lamHat ^ (r + 1) / r) * bk * deriv (powerOracleCost r) x =
      ak * (1 - (lamHat * (bk / ak) ^ (1 / (r + 1)) / x) ^ (r + 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [↓reduceIte, zero_add, div_one, Real.rpow_one, deriv_powerOracleCost_zero hx]
    field_simp [ha.ne', hx.ne']; ring
  · have hr1 : r + 1 ≠ 0 := by linarith
    simp only [hr_pos.ne', ↓reduceIte, deriv_powerOracleCost_pos hr_pos hx]
    rw [Real.div_rpow (mul_nonneg hlam.le (Real.rpow_nonneg (div_pos hb ha).le _)) hx.le,
      Real.mul_rpow hlam.le (Real.rpow_nonneg (div_pos hb ha).le _),
      ← Real.rpow_mul (div_pos hb ha).le, show 1 / (r + 1) * (r + 1) = 1 by field_simp [hr1],
      Real.rpow_one, Real.rpow_neg hx.le, div_eq_mul_inv]
    field_simp [ha.ne', hr_pos.ne']; ring
private lemma rpow_pos_le_one_iff {p y : ℝ} (hp : 0 < p) (hy : 0 < y) : y ^ p ≤ 1 ↔ y ≤ 1 := by
  simpa using Real.rpow_le_rpow_iff hy.le zero_le_one hp
private lemma one_le_rpow_pos_iff {p y : ℝ} (hp : 0 < p) (hy : 0 < y) : 1 ≤ y ^ p ↔ 1 ≤ y := by
  simpa using Real.rpow_le_rpow_iff zero_le_one hy.le hp

/-- Clamped KKT sufficiency for `powerOracleCost r` ($r \ge 0$): any feasible schedule of the form
$\delta^*_k = \max(m \bar{\delta}, \min(M \bar{\delta}, \hat{\lambda} (b_k / a_k)^{1/(r+1)}))$
with $\hat{\lambda} > 0$ is globally optimal. -/
theorem isOptimalAccuracySchedule_of_clamped_powerOracleCost {N : ℕ} {a b : Fin N → ℝ}
    {r δBar m M lamHat : ℝ} {δStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (hr : 0 ≤ r) (hδBar : 0 < δBar) (hm : 0 < m) (hlam : 0 < lamHat)
    (hfeas : δStar ∈ accuracyFeasibleSet b (powerOracleCost r) δBar m M)
    (hclamped : ∀ k, δStar k =
      max (m * δBar) (min (M * δBar) (lamHat * (b k / a k) ^ (1 / (r + 1))))) :
    IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M δStar := by
  have hmδ : 0 < m * δBar := mul_pos hm hδBar
  have hbox := (mem_accuracyFeasibleSet_iff.mp hfeas).1
  set lamTilde := if r = 0 then lamHat else lamHat ^ (r + 1) / r
  have hlamT_nn : 0 ≤ lamTilde := (eq_or_lt_of_le hr).elim
    (fun h ↦ by subst h; simpa [lamTilde] using hlam.le)
    fun h ↦ by simp only [lamTilde, h.ne', ↓reduceIte]; positivity
  set g : Fin N → ℝ := fun k ↦ a k + lamTilde * b k * deriv (powerOracleCost r) (δStar k)
  refine isOptimalAccuracySchedule_of_isMasterKKTPoint (μMinus := fun k ↦ max (g k) 0)
    (μPlus := fun k ↦ max (-g k) 0) hb.le (convexOn_powerOracleCost hr hmδ) (fun x hx ↦
      differentiableAt_powerOracleCost hr (lt_of_lt_of_le hmδ hx.1)) hlamT_nn
    (isMasterKKTPoint_iff.mpr ⟨fun k ↦ ?_, hfeas,
      ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩, fun k ↦ ?_, fun k ↦ ?_⟩)
  · rcases le_total 0 (g k) with hgk | hgk
    · rw [max_eq_left hgk, max_eq_right (neg_nonpos.mpr hgk), sub_zero]
    · rw [max_eq_right hgk, max_eq_left (neg_nonneg.mpr hgk), zero_sub, neg_neg]
  · rcases eq_or_lt_of_le (hbox k).1 with heq | hgt
    · rw [heq, sub_self, zero_mul]
    · have hδk_pos : 0 < δStar k := lt_trans hmδ hgt
      set uk := lamHat * (b k / a k) ^ (1 / (r + 1))
      have huk_pos : 0 < uk := mul_pos hlam (Real.rpow_pos_of_pos (div_pos (hb.pos k) (ha.pos k)) _)
      have hle_u : δStar k ≤ uk := by
        by_contra! hlt; have hcl := hclamped k
        rw [min_eq_right (lt_of_lt_of_le hlt (hbox k).2).le] at hcl
        rcases le_total uk (m * δBar) with hlo | hhi
        · rw [max_eq_left hlo] at hcl; exact hgt.ne' hcl
        · rw [max_eq_right hhi] at hcl; exact hlt.ne' hcl
      have h1 := (one_le_rpow_pos_iff (p := r + 1) (by linarith) (div_pos huk_pos hδk_pos)).mpr
        ((one_le_div hδk_pos).mpr hle_u)
      rw [max_eq_right (show g k ≤ 0 by
        rw [show g k = a k * (1 - (uk / δStar k) ^ (r + 1)) from
          stationarity_powerOracleCost_eq (ha.pos k) (hb.pos k) hr hlam hδk_pos]
        exact mul_nonpos_of_nonneg_of_nonpos (ha.le k) (by linarith)), mul_zero]
  · rcases eq_or_lt_of_le (hbox k).2 with heq | hlt
    · rw [← heq, sub_self, zero_mul]
    · have hδk_pos : 0 < δStar k := lt_of_lt_of_le hmδ (hbox k).1
      set uk := lamHat * (b k / a k) ^ (1 / (r + 1))
      have huk_pos : 0 < uk := mul_pos hlam (Real.rpow_pos_of_pos (div_pos (hb.pos k) (ha.pos k)) _)
      have hu_le : uk ≤ δStar k := by
        by_contra! hgt; have hcl := hclamped k
        rcases le_total (M * δBar) uk with hhi | hlo
        · rw [min_eq_left hhi, max_eq_right ((hbox k).1.trans (hbox k).2)] at hcl; exact hlt.ne hcl
        · rw [min_eq_right hlo, max_eq_right (lt_of_le_of_lt (hbox k).1 hgt).le] at hcl
          exact hgt.ne hcl
      have h1 := (rpow_pos_le_one_iff (p := r + 1) (by linarith) (div_pos huk_pos hδk_pos)).mpr
        ((div_le_one hδk_pos).mpr hu_le)
      rw [max_eq_right (neg_nonpos.mpr (show 0 ≤ g k by
        rw [show g k = a k * (1 - (uk / δStar k) ^ (r + 1)) from
          stationarity_powerOracleCost_eq (ha.pos k) (hb.pos k) hr hlam hδk_pos]
        exact mul_nonneg (ha.le k) (by linarith))), mul_zero]

/-- Interior-anchor KKT necessity for `powerOracleCost r` ($r \ge 0$): if $\delta^*$ is feasible
and optimal with $\delta^*_{k_0} \in (m \bar{\delta}, M \bar{\delta})$, then
$\hat{\lambda} = \delta^*_{k_0} / (b_{k_0} / a_{k_0})^{1/(r+1)} > 0$ clamps all entries. -/
theorem eq_clamped_of_isOptimalAccuracySchedule_powerOracleCost_of_mem_Ioo {N : ℕ}
    {a b : Fin N → ℝ} {r δBar m M : ℝ} {δStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (hr : 0 ≤ r) (hr0 : r = 0 → M * δBar ≤ 1) (hδBar : 0 < δBar) (hm : 0 < m)
    (hfeas : δStar ∈ accuracyFeasibleSet b (powerOracleCost r) δBar m M)
    (hopt : IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M δStar)
    {k₀ : Fin N} (hk₀ : δStar k₀ ∈ Set.Ioo (m * δBar) (M * δBar)) :
    0 < δStar k₀ / (b k₀ / a k₀) ^ (1 / (r + 1)) ∧
      ∀ k, δStar k = max (m * δBar) (min (M * δBar)
        ((δStar k₀ / (b k₀ / a k₀) ^ (1 / (r + 1))) * (b k / a k) ^ (1 / (r + 1)))) := by
  have hmδ : 0 < m * δBar := mul_pos hm hδBar
  have hB := isTunableOracleCost_powerOracleCost hb hr hmδ hr0
  obtain ⟨lamTilde, _, μMinus, μPlus, hkkt⟩ := exists_isMasterKKTPoint_of_isOptimalAccuracySchedule
    ha hB (fun x hx ↦ differentiableAt_powerOracleCost hr (lt_of_lt_of_le hmδ hx.1)) hfeas hopt
    ⟨k₀, hk₀⟩
  rcases isMasterKKTPoint_iff.mp hkkt with ⟨hstat, _, ⟨hμm_nn, hμp_nn⟩, hcm, hcp⟩
  have hbox := (mem_accuracyFeasibleSet_iff.mp hfeas).1; have hMM := lt_trans hk₀.1 hk₀.2
  have hδk₀_pos : 0 < δStar k₀ := lt_trans hmδ hk₀.1
  set lamHat := δStar k₀ / (b k₀ / a k₀) ^ (1 / (r + 1))
  have hlam_pos : 0 < lamHat :=
    div_pos hδk₀_pos (Real.rpow_pos_of_pos (div_pos (hb.pos k₀) (ha.pos k₀)) _)
  have hstat_k₀ : a k₀ + lamTilde * b k₀ * deriv (powerOracleCost r) (δStar k₀) = 0 := by
    rw [hstat k₀, (mul_eq_zero.mp (hcm k₀)).resolve_left (by linarith [hk₀.1]),
      (mul_eq_zero.mp (hcp k₀)).resolve_left (by linarith [hk₀.2]), sub_zero]
  have hlamT_eq : lamTilde = if r = 0 then lamHat else lamHat ^ (r + 1) / r := by
    have hstat_hat := stationarity_powerOracleCost_eq (ha.pos k₀) (hb.pos k₀) hr hlam_pos hδk₀_pos
    rw [show lamHat * (b k₀ / a k₀) ^ (1 / (r + 1)) / δStar k₀ = 1 by
        dsimp [lamHat]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (div_pos (hb.pos k₀)
          (ha.pos k₀)) _).ne', div_self hδk₀_pos.ne'],
      Real.one_rpow, sub_self, mul_zero] at hstat_hat
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (lamTilde - (if r = 0 then lamHat else
      lamHat ^ (r + 1) / r)) * (b k₀ * deriv (powerOracleCost r) (δStar k₀)) = 0 by
      linarith)).resolve_right (mul_neg_of_pos_of_neg (hb.pos k₀) (hB.deriv_neg_on_Ioo hk₀)).ne)
  refine ⟨hlam_pos, fun k ↦ ?_⟩
  have hδk_pos : 0 < δStar k := lt_of_lt_of_le hmδ (hbox k).1
  set uk := lamHat * (b k / a k) ^ (1 / (r + 1))
  have huk_pos : 0 < uk := mul_pos hlam_pos (Real.rpow_pos_of_pos (div_pos (hb.pos k) (ha.pos k)) _)
  have hgk : a k * (1 - (uk / δStar k) ^ (r + 1)) = μMinus k - μPlus k := by
    rw [← hstat k, hlamT_eq]
    exact (stationarity_powerOracleCost_eq (ha.pos k) (hb.pos k) hr hlam_pos hδk_pos).symm
  have hμm_k : 0 ≤ μMinus k := hμm_nn k; have hμp_k : 0 ≤ μPlus k := hμp_nn k
  rcases eq_or_lt_of_le (hbox k).1 with h_min | h_gt
  · have hμp : μPlus k = 0 := (mul_eq_zero.mp (hcp k)).resolve_left (by linarith)
    have hpow : (uk / δStar k) ^ (r + 1) ≤ 1 := by
      linarith [nonneg_of_mul_nonneg_right (show 0 ≤ a k * (1 - (uk / δStar k) ^ (r + 1)) by
        linarith) (ha.pos k)]
    have huk_le : uk ≤ m * δBar := h_min ▸ (div_le_one hδk_pos).mp
      ((rpow_pos_le_one_iff (p := r + 1) (by linarith) (div_pos huk_pos hδk_pos)).mp hpow)
    rw [min_eq_right (huk_le.trans hMM.le), max_eq_left huk_le, h_min]
  · rcases eq_or_lt_of_le (hbox k).2 with h_max | h_lt
    · have hμm : μMinus k = 0 := (mul_eq_zero.mp (hcm k)).resolve_left (by linarith)
      have hpow : 1 ≤ (uk / δStar k) ^ (r + 1) := by
        linarith [nonpos_of_mul_nonpos_right (show a k * (1 - (uk / δStar k) ^ (r + 1)) ≤ 0 by
          linarith) (ha.pos k)]
      have huk_ge : M * δBar ≤ uk := h_max ▸ (one_le_div hδk_pos).mp
        ((one_le_rpow_pos_iff (p := r + 1) (by linarith) (div_pos huk_pos hδk_pos)).mp hpow)
      rw [min_eq_left huk_ge, max_eq_right hMM.le, h_max]
    · have hμm : μMinus k = 0 := (mul_eq_zero.mp (hcm k)).resolve_left (by linarith)
      have hμp : μPlus k = 0 := (mul_eq_zero.mp (hcp k)).resolve_left (by linarith)
      have hpow : (uk / δStar k) ^ (r + 1) = 1 := by
        linarith [(mul_eq_zero.mp (show a k * (1 - (uk / δStar k) ^ (r + 1)) = 0 by
          linarith)).resolve_left (ha.pos k).ne']
      have huk_eq : uk = δStar k := (div_eq_one_iff_eq hδk_pos.ne').mp (le_antisymm
        ((rpow_pos_le_one_iff (p := r + 1) (by linarith) (div_pos huk_pos hδk_pos)).mp hpow.le)
        ((one_le_rpow_pos_iff (p := r + 1) (by linarith) (div_pos huk_pos hδk_pos)).mp hpow.ge))
      rw [huk_eq, min_eq_right h_lt.le, max_eq_right h_gt.le]

/-- Closed-form unclamped accuracy schedule for power oracle cost $h_r$ ($r > 0$). -/
noncomputable def unclampedAccuracySchedule {N : ℕ} (a b : Fin N → ℝ) (r δBar : ℝ)
    (k : Fin N) : ℝ :=
  δBar * ((∑ j, (b j * a j ^ r) ^ (1 / (r + 1))) / ∑ j, b j) ^ (1 / r) *
    (b k / a k) ^ (1 / (r + 1))
theorem unclampedAccuracySchedule_def {N : ℕ} (a b : Fin N → ℝ) (r δBar : ℝ) :
    unclampedAccuracySchedule a b r δBar = fun k ↦
      δBar * ((∑ j, (b j * a j ^ r) ^ (1 / (r + 1))) / ∑ j, b j) ^ (1 / r) *
        (b k / a k) ^ (1 / (r + 1)) := by rfl
@[simp, grind =]
theorem unclampedAccuracySchedule_apply {N : ℕ} (a b : Fin N → ℝ) (r δBar : ℝ) (k : Fin N) :
    unclampedAccuracySchedule a b r δBar k =
      δBar * ((∑ j, (b j * a j ^ r) ^ (1 / (r + 1))) / ∑ j, b j) ^ (1 / r) *
        (b k / a k) ^ (1 / (r + 1)) := by rfl

/-- Closed-form unclamped accuracy schedule for logarithmic oracle cost $h_0(\delta) =
-\log(\delta)$. -/
noncomputable def unclampedLogAccuracySchedule {N : ℕ} (a b : Fin N → ℝ) (δBar : ℝ)
    (k : Fin N) : ℝ :=
  δBar * (∏ j, (b j / a j) ^ (-b j)) ^ (1 / ∑ j, b j) * (b k / a k)
theorem unclampedLogAccuracySchedule_def {N : ℕ} (a b : Fin N → ℝ) (δBar : ℝ) :
    unclampedLogAccuracySchedule a b δBar = fun k ↦
      δBar * (∏ j, (b j / a j) ^ (-b j)) ^ (1 / ∑ j, b j) * (b k / a k) := by rfl
@[simp, grind =]
theorem unclampedLogAccuracySchedule_apply {N : ℕ} (a b : Fin N → ℝ) (δBar : ℝ) (k : Fin N) :
    unclampedLogAccuracySchedule a b δBar k =
      δBar * (∏ j, (b j / a j) ^ (-b j)) ^ (1 / ∑ j, b j) * (b k / a k) := by rfl

private lemma prod_rpow_neg_eq_exp {N : ℕ} {a b : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (s : Finset (Fin N)) :
    ∏ j ∈ s, (b j / a j) ^ (-b j) = Real.exp (-∑ j ∈ s, b j * Real.log (b j / a j)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Real.rpow_def_of_pos (div_pos (hb.pos j) (ha.pos j)), mul_neg, mul_comm]

/-- Exponential-logarithm identity for `unclampedLogAccuracySchedule`. -/
theorem unclampedLogAccuracySchedule_eq_exp {N : ℕ} {a b : Fin N → ℝ} (ha : CoordLt 0 a)
    (hb : CoordLt 0 b) (δBar : ℝ) (k : Fin N) :
    unclampedLogAccuracySchedule a b δBar k =
      δBar * Real.exp (-(∑ j, b j * Real.log (b j / a j)) / ∑ j, b j) * (b k / a k) := by
  rw [unclampedLogAccuracySchedule_apply, prod_rpow_neg_eq_exp ha hb Finset.univ,
    ← Real.exp_mul, mul_one_div]

private lemma b_mul_ratio_rpow_neg {ak bk r : ℝ} (ha : 0 < ak) (hb : 0 < bk) (hr : 0 < r) :
    bk * ((bk / ak) ^ (1 / (r + 1))) ^ (-r) = (bk * ak ^ r) ^ (1 / (r + 1)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hexp : 1 + -(r / (r + 1)) = 1 / (r + 1) := by field_simp [hr1]; ring
  rw [← Real.rpow_mul (div_pos hb ha).le, Real.div_rpow hb.le ha.le,
    show 1 / (r + 1) * -r = -(r / (r + 1)) by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le,
    div_inv_eq_mul, mul_comm (bk ^ (r / (r + 1)))⁻¹, ← mul_assoc, ← Real.rpow_neg hb.le,
    mul_right_comm bk, ← Real.rpow_one_add' hb.le (by rw [hexp]; positivity), hexp,
    Real.mul_rpow hb.le (Real.rpow_nonneg ha.le r), ← Real.rpow_mul ha.le,
    show r * (1 / (r + 1)) = r / (r + 1) by ring]

/-- Unconditional budget satisfaction of `unclampedAccuracySchedule` for $r > 0$. -/
theorem oracleBudget_unclampedAccuracySchedule {N : ℕ} {a b : Fin N → ℝ} {r δBar : ℝ}
    (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hδBar : 0 < δBar) :
    oracleBudget b (powerOracleCost r) (unclampedAccuracySchedule a b r δBar) =
      oracleBudget b (powerOracleCost r) (fun _ ↦ δBar) := by
  set S := ∑ j, (b j * a j ^ r) ^ (1 / (r + 1)); set B := ∑ j, b j
  have hS_pos : 0 < S := Finset.sum_pos
    (fun j _ ↦ Real.rpow_pos_of_pos (mul_pos (hb.pos j) (Real.rpow_pos_of_pos (ha.pos j) r)) _)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hB_pos : 0 < B := Finset.sum_pos (fun j _ ↦ hb.pos j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set c := δBar * (S / B) ^ (1 / r)
  have hc_pos : 0 < c := mul_pos hδBar (Real.rpow_pos_of_pos (div_pos hS_pos hB_pos) _)
  have hc_pow : c ^ (-r) = δBar ^ (-r) * (B / S) := by
    rw [show c = δBar * (S / B) ^ (1 / r) from rfl, Real.mul_rpow hδBar.le
      (Real.rpow_nonneg (div_pos hS_pos hB_pos).le _), ← Real.rpow_mul (div_pos hS_pos hB_pos).le,
      show 1 / r * -r = -1 by field_simp [hr.ne'], Real.rpow_neg_one, inv_div]
  rw [oracleBudget_apply, oracleBudget_const, powerOracleCost_of_pos hr]
  have hterm : ∀ k : Fin N, b k * powerOracleCost r (unclampedAccuracySchedule a b r δBar k) =
      c ^ (-r) * (b k * a k ^ r) ^ (1 / (r + 1)) := fun k ↦ by
    rw [powerOracleCost_of_pos hr, unclampedAccuracySchedule_apply,
      Real.mul_rpow hc_pos.le (Real.rpow_nonneg (div_pos (hb.pos k) (ha.pos k)).le _),
      ← mul_assoc, mul_comm (b k), mul_assoc, b_mul_ratio_rpow_neg (ha.pos k) (hb.pos k) hr]
  simp only [hterm, ← Finset.mul_sum, hc_pow]; field_simp [hS_pos.ne']; dsimp [S, B]; ring

/-- Optimality of `unclampedAccuracySchedule` when box-feasible in
$[m \bar{\delta}, M \bar{\delta}]$ ($r > 0$). -/
theorem isOptimalAccuracySchedule_unclampedAccuracySchedule {N : ℕ} {a b : Fin N → ℝ}
    {r δBar m M : ℝ} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r)
    (hδBar : 0 < δBar) (hm : 0 < m)
    (hbox : ∀ k, unclampedAccuracySchedule a b r δBar k ∈ Set.Icc (m * δBar) (M * δBar)) :
    unclampedAccuracySchedule a b r δBar ∈ accuracyFeasibleSet b (powerOracleCost r) δBar m M ∧
      IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M
        (unclampedAccuracySchedule a b r δBar) := by
  have hS_pos : 0 < ∑ j, (b j * a j ^ r) ^ (1 / (r + 1)) := Finset.sum_pos
    (fun j _ ↦ Real.rpow_pos_of_pos (mul_pos (hb.pos j) (Real.rpow_pos_of_pos (ha.pos j) r)) _)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hB_pos : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb.pos j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hfeas := mem_accuracyFeasibleSet_iff.mpr
    ⟨hbox, oracleBudget_unclampedAccuracySchedule hN ha hb hr hδBar⟩
  refine ⟨hfeas, isOptimalAccuracySchedule_of_clamped_powerOracleCost ha hb hr.le hδBar hm
    (mul_pos hδBar (Real.rpow_pos_of_pos (div_pos hS_pos hB_pos) (1 / r))) hfeas fun k ↦ ?_⟩
  rw [← unclampedAccuracySchedule_apply, min_eq_right (hbox k).2, max_eq_right (hbox k).1]

/-- Box-feasibility characterization of optimality for `unclampedAccuracySchedule` ($r > 0$). -/
theorem isOptimalAccuracySchedule_unclampedAccuracySchedule_iff {N : ℕ} {a b : Fin N → ℝ}
    {r δBar m M : ℝ} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r)
    (hδBar : 0 < δBar) (hm : 0 < m) :
    (unclampedAccuracySchedule a b r δBar ∈ accuracyFeasibleSet b (powerOracleCost r) δBar m M ∧
        IsOptimalAccuracySchedule a b (powerOracleCost r) δBar m M
          (unclampedAccuracySchedule a b r δBar)) ↔
      ∀ k, unclampedAccuracySchedule a b r δBar k ∈ Set.Icc (m * δBar) (M * δBar) :=
  ⟨fun h ↦ (mem_accuracyFeasibleSet_iff.mp h.1).1,
    isOptimalAccuracySchedule_unclampedAccuracySchedule hN ha hb hr hδBar hm⟩

/-- Unconditional budget satisfaction of `unclampedLogAccuracySchedule` for $r = 0$. -/
theorem oracleBudget_unclampedLogAccuracySchedule {N : ℕ} {a b : Fin N → ℝ} {δBar : ℝ}
    (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hδBar : 0 < δBar) :
    oracleBudget b (powerOracleCost 0) (unclampedLogAccuracySchedule a b δBar) =
      oracleBudget b (powerOracleCost 0) (fun _ ↦ δBar) := by
  have hB_pos : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb.pos j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [oracleBudget_apply, oracleBudget_const, powerOracleCost_zero]
  set E := -(∑ j, b j * Real.log (b j / a j)) / ∑ j, b j
  have hterm : ∀ k : Fin N, b k * powerOracleCost 0 (unclampedLogAccuracySchedule a b δBar k) =
      -(b k * Real.log δBar) - b k * E - b k * Real.log (b k / a k) := fun k ↦ by
    rw [powerOracleCost_zero, unclampedLogAccuracySchedule_eq_exp ha hb,
      Real.log_mul (mul_pos hδBar (Real.exp_pos _)).ne' (div_pos (hb.pos k) (ha.pos k)).ne',
      Real.log_mul hδBar.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  dsimp [E]; field_simp [hB_pos.ne']; ring

/-- Optimality of `unclampedLogAccuracySchedule` ($r = 0$) when box-feasible in
$[m \bar{\delta}, M \bar{\delta}]$. -/
theorem isOptimalAccuracySchedule_unclampedLogAccuracySchedule {N : ℕ} {a b : Fin N → ℝ}
    {δBar m M : ℝ} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hδBar : 0 < δBar)
    (hm : 0 < m)
    (hbox : ∀ k, unclampedLogAccuracySchedule a b δBar k ∈ Set.Icc (m * δBar) (M * δBar)) :
    unclampedLogAccuracySchedule a b δBar ∈ accuracyFeasibleSet b (powerOracleCost 0) δBar m M ∧
      IsOptimalAccuracySchedule a b (powerOracleCost 0) δBar m M
        (unclampedLogAccuracySchedule a b δBar) := by
  have hfeas := mem_accuracyFeasibleSet_iff.mpr
    ⟨hbox, oracleBudget_unclampedLogAccuracySchedule hN ha hb hδBar⟩
  have hprod_pos : 0 < ∏ j, (b j / a j) ^ (-b j) :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (div_pos (hb.pos j) (ha.pos j)) _
  refine ⟨hfeas, isOptimalAccuracySchedule_of_clamped_powerOracleCost ha hb le_rfl hδBar hm
    (mul_pos hδBar (Real.rpow_pos_of_pos hprod_pos (1 / ∑ j, b j))) hfeas fun k ↦ ?_⟩
  simp only [zero_add, div_one, Real.rpow_one, ← unclampedLogAccuracySchedule_apply,
    min_eq_right (hbox k).2, max_eq_right (hbox k).1]

/-- Box-feasibility characterization of optimality for `unclampedLogAccuracySchedule` ($r = 0$). -/
theorem isOptimalAccuracySchedule_unclampedLogAccuracySchedule_iff {N : ℕ} {a b : Fin N → ℝ}
    {δBar m M : ℝ} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hδBar : 0 < δBar)
    (hm : 0 < m) :
    (unclampedLogAccuracySchedule a b δBar ∈ accuracyFeasibleSet b (powerOracleCost 0) δBar m M ∧
        IsOptimalAccuracySchedule a b (powerOracleCost 0) δBar m M
          (unclampedLogAccuracySchedule a b δBar)) ↔
      ∀ k, unclampedLogAccuracySchedule a b δBar k ∈ Set.Icc (m * δBar) (M * δBar) :=
  ⟨fun h ↦ (mem_accuracyFeasibleSet_iff.mp h.1).1,
    isOptimalAccuracySchedule_unclampedLogAccuracySchedule hN ha hb hδBar hm⟩

/-! ### 2. Power-Exponent Asymptotics and Quadratic-Growth Decay Bound -/

/-- Entrywise limit $\bar{\delta}$ of `unclampedAccuracySchedule` as $r \to +\infty$. -/
theorem tendsto_unclampedAccuracySchedule_atTop {N : ℕ} {a b : Fin N → ℝ} (ha : CoordLt 0 a)
    (hb : CoordLt 0 b) (δBar : ℝ) (k : Fin N) :
    Filter.Tendsto (fun r ↦ unclampedAccuracySchedule a b r δBar k) Filter.atTop (nhds δBar) := by
  have hinv1 : Filter.Tendsto (fun r : ℝ ↦ 1 / (r + 1)) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)).congr
      fun r ↦ (one_div (r + 1)).symm
  have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - 1 / (r + 1)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv1
  have hterm : ∀ j : Fin N, Filter.Tendsto (fun r : ℝ ↦ (b j * a j ^ r) ^ (1 / (r + 1)))
      Filter.atTop (nhds (a j)) := fun j ↦ by
    have hb_lim := ((Real.continuous_const_rpow (hb.pos j).ne').tendsto 0).comp hinv1
    have ha_lim := ((Real.continuous_const_rpow (ha.pos j).ne').tendsto 1).comp hsub
    rw [Real.rpow_zero] at hb_lim; rw [Real.rpow_one] at ha_lim
    refine (show Filter.Tendsto (fun r : ℝ ↦ b j ^ (1 / (r + 1)) * a j ^ (1 - 1 / (r + 1)))
      Filter.atTop (nhds (a j)) by simpa using hb_lim.mul ha_lim).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have hr1 : r + 1 ≠ 0 := by linarith
    rw [Real.mul_rpow (hb.le j) (Real.rpow_nonneg (ha.le j) r), ← Real.rpow_mul (ha.le j),
      show r * (1 / (r + 1)) = 1 - 1 / (r + 1) by field_simp [hr1]; ring]
  have hA_pos : 0 < ∑ j, a j := Finset.sum_pos (fun j _ ↦ ha.pos j) ⟨k, Finset.mem_univ k⟩
  have hB_pos : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb.pos j) ⟨k, Finset.mem_univ k⟩
  have hpow1 : Filter.Tendsto
      (fun r : ℝ ↦ ((∑ j, (b j * a j ^ r) ^ (1 / (r + 1))) / ∑ j, b j) ^ (1 / r))
      Filter.atTop (nhds 1) := by
    simpa using ((tendsto_finsetSum Finset.univ fun j _ ↦ hterm j).div_const _).rpow
      (tendsto_inv_atTop_zero.congr fun r ↦ (one_div r).symm)
      (Or.inl (div_pos hA_pos hB_pos).ne')
  have hpow2 : Filter.Tendsto (fun r : ℝ ↦ (b k / a k) ^ (1 / (r + 1))) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using
      ((Real.continuous_const_rpow (div_pos (hb.pos k) (ha.pos k)).ne').tendsto 0).comp hinv1
  simpa [unclampedAccuracySchedule_apply] using (tendsto_const_nhds.mul hpow1).mul hpow2

/-- Entrywise limit `unclampedLogAccuracySchedule a b δBar k` of `unclampedAccuracySchedule` as
$r \to 0^+$. -/
theorem tendsto_unclampedAccuracySchedule_nhdsWithin_zero {N : ℕ} {a b : Fin N → ℝ}
    (ha : CoordLt 0 a) (hb : CoordLt 0 b) (δBar : ℝ) (k : Fin N) :
    Filter.Tendsto (fun r ↦ unclampedAccuracySchedule a b r δBar k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (unclampedLogAccuracySchedule a b δBar k)) := by
  have hB_pos : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb.pos j) ⟨k, Finset.mem_univ k⟩
  set g : Fin N → ℝ → ℝ := fun j r ↦ b j * Real.exp ((r / (r + 1)) * Real.log (a j / b j))
  have hg_d : ∀ j : Fin N, HasDerivAt (g j) (b j * Real.log (a j / b j)) 0 := fun j ↦ by
    have hq : HasDerivAt (fun r : ℝ ↦ r / (r + 1)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_div ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ))
        (by norm_num)
    simpa [g] using (hq.mul_const (Real.log (a j / b j))).exp.const_mul (b j)
  set S : ℝ → ℝ := fun r ↦ ∑ j, g j r; set f : ℝ → ℝ := fun r ↦ Real.log (S r / ∑ j, b j)
  have hf_d : HasDerivAt f ((∑ j, b j * Real.log (a j / b j)) / ∑ j, b j) 0 := by
    have h1 : (∑ i, g i 0) / ∑ j, b j = 1 := by simp [g, div_self hB_pos.ne']
    have hlog := ((HasDerivAt.fun_sum fun j _ ↦ hg_d j).div_const (∑ j, b j)).log
      (by rw [h1]; norm_num)
    rwa [h1, div_one] at hlog
  have hf_slope : Filter.Tendsto (fun r : ℝ ↦ f r / r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∑ j, b j * Real.log (a j / b j)) / ∑ j, b j)) := by
    have hf0 : f 0 = 0 := by simp [f, S, g, div_self hB_pos.ne']
    exact ((hasDerivAt_iff_tendsto_slope.mp hf_d).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ hr ↦ ne_of_gt hr)).congr
      fun r ↦ by simp [slope_def_field, hf0]
  have hexp_lim : Filter.Tendsto
      (fun r : ℝ ↦ ((∑ j, (b j * a j ^ r) ^ (1 / (r + 1))) / ∑ j, b j) ^ (1 / r))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-(∑ j, b j * Real.log (b j / a j)) / ∑ j, b j))) := by
    rw [show -(∑ j, b j * Real.log (b j / a j)) / ∑ j, b j =
        (∑ j, b j * Real.log (a j / b j)) / ∑ j, b j by
      congr 1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← inv_div (b j) (a j), Real.log_inv]; ring]
    refine ((Real.continuous_exp.tendsto _).comp hf_slope).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr_pos : 0 < r := hr; have hr1 : r + 1 ≠ 0 := by linarith
    have hexp_r : 1 + -(r / (r + 1)) = 1 / (r + 1) := by field_simp [hr1]; ring
    have hS_eq : S r = ∑ j, (b j * a j ^ r) ^ (1 / (r + 1)) := Finset.sum_congr rfl fun j _ ↦ by
      dsimp [g]
      rw [mul_comm (r / (r + 1)), ← Real.rpow_def_of_pos (div_pos (ha.pos j) (hb.pos j)),
        Real.div_rpow (ha.le j) (hb.le j), mul_div_left_comm, div_eq_mul_inv (b j),
        ← Real.rpow_neg (hb.le j), ← Real.rpow_one_add' (hb.le j) (by rw [hexp_r]; positivity),
        hexp_r, Real.mul_rpow (hb.le j) (Real.rpow_nonneg (ha.le j) r), ← Real.rpow_mul (ha.le j),
        show r * (1 / (r + 1)) = r / (r + 1) by ring, mul_comm]
    have hSr_pos : 0 < S r := hS_eq ▸ Finset.sum_pos (fun j _ ↦ Real.rpow_pos_of_pos
      (mul_pos (hb.pos j) (Real.rpow_pos_of_pos (ha.pos j) r)) _) ⟨k, Finset.mem_univ k⟩
    rw [← hS_eq, Real.rpow_def_of_pos (div_pos hSr_pos hB_pos), mul_one_div]; rfl
  have hpow2 : Filter.Tendsto (fun r : ℝ ↦ (b k / a k) ^ (1 / (r + 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (b k / a k)) := by
    have hexp : Filter.Tendsto (fun r : ℝ ↦ 1 / (r + 1)) (nhds 0) (nhds 1) := by
      have h := ((Filter.tendsto_id (x := nhds (0 : ℝ))).add
        (tendsto_const_nhds (x := (1 : ℝ)))).inv₀ (by norm_num)
      simpa only [zero_add, inv_one, one_div, id_eq] using h
    have hlim := ((Real.continuous_const_rpow (div_pos (hb.pos k) (ha.pos k)).ne').tendsto 1).comp
      hexp
    rw [Real.rpow_one] at hlim; exact hlim.mono_left nhdsWithin_le_nhds
  rw [unclampedLogAccuracySchedule_eq_exp ha hb]
  simpa [unclampedAccuracySchedule_apply] using (tendsto_const_nhds.mul hexp_lim).mul hpow2

/-- Explicit $O((k + 1)^{-1})$ decay bound for `unclampedAccuracySchedule` when $r = 1$,
$b_k = 1$, and $a_k \ge c (k + 1)^2$ ($c > 0$). -/
theorem iAFB_unclampedAccuracySchedule_le {N : ℕ} {a : Fin N → ℝ} {c δBar : ℝ}
    (ha : CoordLt 0 a) (hc : 0 < c) (hδBar : 0 ≤ δBar) (k : Fin N)
    (hquad : c * ((k : ℝ) + 1) ^ 2 ≤ a k) :
    unclampedAccuracySchedule a (fun _ ↦ 1) 1 δBar k ≤
      (δBar * ((∑ j, a j ^ (1 / 2 : ℝ)) / (N : ℝ)) * c ^ (-(1 / 2 : ℝ))) * ((k : ℝ) + 1)⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv_le : (1 / a k) ^ (1 / 2 : ℝ) ≤ c ^ (-(1 / 2 : ℝ)) * ((k : ℝ) + 1)⁻¹ :=
    calc (1 / a k) ^ (1 / 2 : ℝ)
        ≤ (1 / (c * ((k : ℝ) + 1) ^ 2)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow
          (one_div_nonneg.mpr (ha.le k))
          (one_div_le_one_div_of_le (mul_pos hc (pow_pos hk1 2)) hquad) (by norm_num)
      _ = c ^ (-(1 / 2 : ℝ)) * ((k : ℝ) + 1)⁻¹ := by
          rw [one_div, Real.inv_rpow (mul_nonneg hc.le (sq_nonneg _)),
            Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast ((k : ℝ) + 1) 2,
            ← Real.rpow_mul hk1.le, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
            Real.rpow_one, mul_inv, Real.rpow_neg hc.le]
  rw [unclampedAccuracySchedule_apply, show (1 : ℝ) + 1 = 2 by norm_num]
  simp only [one_mul, Real.rpow_one, div_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [mul_assoc (δBar * _)]
  exact mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hδBar
    (div_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (ha.le j) _) (Nat.cast_nonneg N)))

end Papers.arxiv_2309_07787
