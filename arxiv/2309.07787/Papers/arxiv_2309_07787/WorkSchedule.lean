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

public import Papers.arxiv_2309_07787.PowerCost

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Work-Controlled Optimal Inexactness Schedules and Online Recursion

Existence, uniqueness, KKT optimality characterizations, closed-form unclamped and cutoff
schedules, power-exponent asymptotics, and online iteration recursions for the work-controlled
master problem in tunable oracle methods under standard Lean axioms.

## Main declarations
* `const_mem_workFeasibleSet`, `strictConvexOn_workObjective_invPowerOracleCost`,
  `eq_of_isOptimalWorkSchedule`, `existsUnique_isOptimalWorkSchedule`,
  `isOptimalWorkSchedule_of_clamped`, `le_of_isOptimalWorkSchedule_of_prod_le`,
  `le_of_isOptimalWorkSchedule_of_inv_ge`, `eq_of_isOptimalWorkSchedule_of_prod_eq`,
  `monotone_optimalWorkSchedule_comp_symm`, `eq_clamped_of_isOptimalWorkSchedule_of_mem_Ioo`.
* `unclampedWorkSchedule`, `isOptimalWorkSchedule_unclampedWorkSchedule`,
  `tendsto_unclampedWorkSchedule_nhdsWithin_zero`, `tendsto_unclampedWorkSchedule_atTop`,
  `cutoffWorkMultiplier`, `exists_cutoff_optimalWorkSchedule_powerOracleCost`.
* `optimalWorkSchedule_online_recursion`, `exists_counterexample_boundary_work_recursion`,
  `exists_nontrivial_cutoff_optimalWorkSchedule`.

## Source correspondence
* Sections 3.3.1–3.3.2 & Appendix A.4 (`TOM.tex`, lines 510–576, 918–931, `arXiv:2309.07787v1`):
  `\label{eq:master_problem_manual}`, `\label{eq:two_work}`.

## Formalization Notes
* Boundary anchor discrepancy in Section 3.3.2 (`\eqref{eq:work_optimal_simplified_contd}`,
  `TOM.tex` lines 567–570) of `arXiv:2309.07787v1`: line 567 states the online recursion for
  $\omega^*_k \in [\omega_M, \omega_m]$, which can fail when $\omega^*_k$ is strictly clamped at
  $\omega_M$ or $\omega_m$ (`exists_counterexample_boundary_work_recursion`); restricting to
  $\omega^*_k \in (\omega_M, \omega_m)$ repairs it (`optimalWorkSchedule_online_recursion`).
-/

public section

namespace Papers.arxiv_2309_07787

/-! ### 1. Convexity, Existence, Uniqueness, and KKT Characterization for Work Schedules -/

/-- Uniform schedule feasibility in `workFeasibleSet ωBar ωMin ωMax` for $N > 0$. -/
theorem const_mem_workFeasibleSet {N : ℕ} {ωBar ωMin ωMax : ℝ} (hN : 0 < N)
    (hMin : ωMin ≤ ωBar / (N : ℝ)) (hMax : ωBar / (N : ℝ) ≤ ωMax) :
    (fun _ : Fin N ↦ ωBar / (N : ℝ)) ∈ workFeasibleSet ωBar ωMin ωMax := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact mem_workFeasibleSet_iff.mpr ⟨fun _ ↦ ⟨hMin, hMax⟩, by simp [mul_div_cancel₀ _ hN_ne]⟩

private lemma convex_and_isCompact_workFeasibleSet {N : ℕ} (ωBar ωMin ωMax : ℝ) :
    Convex ℝ (workFeasibleSet (N := N) ωBar ωMin ωMax) ∧
      IsCompact (workFeasibleSet (N := N) ωBar ωMin ωMax) := by
  refine ⟨fun ω₁ h₁ ω₂ h₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_, ?_⟩
  · rcases mem_workFeasibleSet_iff.mp h₁ with ⟨hb₁, hs₁⟩
    rcases mem_workFeasibleSet_iff.mp h₂ with ⟨hb₂, hs₂⟩
    exact mem_workFeasibleSet_iff.mpr ⟨fun k ↦ convex_Icc ωMin ωMax (hb₁ k) (hb₂ k) ht₁ ht₂ ht,
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, ← add_mul, ht]⟩
  · rw [show workFeasibleSet (N := N) ωBar ωMin ωMax =
        Set.Icc (fun _ : Fin N ↦ ωMin) (fun _ : Fin N ↦ ωMax) ∩ {ω | ∑ k, ω k = ωBar} by
      ext ω; simp [mem_workFeasibleSet_iff, Pi.le_def, Set.mem_Icc, forall_and]]
    exact isCompact_Icc.inter_right
      (isClosed_eq (continuous_finsetSum _ fun k _ ↦ continuous_apply k) continuous_const)

private noncomputable def workScale (ak bk r : ℝ) : ℝ := (ak ^ r * bk) ^ (1 / (r + 1))
private lemma workScale_pos {ak bk : ℝ} (ha : 0 < ak) (hb : 0 < bk) (r : ℝ) :
    0 < workScale ak bk r := Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos ha r) hb) _

private lemma hasDerivAt_workTerm {ak bk r x : ℝ} (ha : 0 < ak) (hb : 0 < bk) (hr : 0 < r)
    (hx : 0 < x) : HasDerivAt (fun z ↦ ak * invPowerOracleCost r (z / bk))
      (-(1 / r) * (x / workScale ak bk r) ^ (-(r + 1) / r)) x := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hc_pos := workScale_pos ha hb r
  have h1 : HasDerivAt (fun z : ℝ ↦ z / bk) (1 / bk) x := by
    simpa using (hasDerivAt_id x).div_const bk
  have h2 := Real.hasDerivAt_rpow_const (x := x / bk) (p := -1 / r) (Or.inl (div_pos hx hb).ne')
  refine (show HasDerivAt (fun z ↦ ak * invPowerOracleCost r (z / bk))
      (ak * (((-1 / r) * (x / bk) ^ (-1 / r - 1)) * (1 / bk))) x by
    rw [invPowerOracleCost_def]; exact (h2.comp x h1).const_mul ak).congr_deriv ?_
  have hbk_pow : bk ^ (-(r + 1) / r) * bk = (bk ^ (1 / r))⁻¹ := by
    rw [← Real.rpow_add_one hb.ne', show -(r + 1) / r + 1 = -(1 / r) by field_simp [hr.ne']; ring,
      Real.rpow_neg hb.le]
  have hc_neg : (workScale ak bk r) ^ (-(r + 1) / r) = (ak * bk ^ (1 / r))⁻¹ := by
    rw [show -(r + 1) / r = -((r + 1) / r) by ring, Real.rpow_neg hc_pos.le, workScale,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ha.le r) hb.le),
      show 1 / (r + 1) * ((r + 1) / r) = 1 / r by field_simp [hr.ne', hr1],
      Real.mul_rpow (Real.rpow_nonneg ha.le r) hb.le, ← Real.rpow_mul ha.le,
      show r * (1 / r) = 1 by field_simp [hr.ne'], Real.rpow_one]
  rw [show -1 / r - 1 = -(r + 1) / r by field_simp [hr.ne']; ring,
    Real.div_rpow hx.le hb.le, Real.div_rpow hx.le hc_pos.le, hc_neg]
  have hbr_ne : bk ^ (1 / r) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  calc ak * ((-1 / r * (x ^ (-(r + 1) / r) / bk ^ (-(r + 1) / r))) * (1 / bk))
      = (-1 / r) * x ^ (-(r + 1) / r) * (ak / (bk ^ (-(r + 1) / r) * bk)) := by ring
    _ = -(1 / r) * (x ^ (-(r + 1) / r) / (ak * bk ^ (1 / r))⁻¹) := by
        rw [hbk_pow]; field_simp [ha.ne', hbr_ne]
private lemma strictMonoOn_workTerm_deriv {ak bk r : ℝ} (ha : 0 < ak) (hb : 0 < bk) (hr : 0 < r) :
    StrictMonoOn (fun x ↦ -(1 / r) * (x / workScale ak bk r) ^ (-(r + 1) / r)) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ mul_lt_mul_of_neg_left
    (Real.rpow_lt_rpow_of_neg (div_pos hx (workScale_pos ha hb r))
      ((div_lt_div_iff_of_pos_right (workScale_pos ha hb r)).mpr hxy)
      (div_neg_of_neg_of_pos (by linarith) hr))
    (neg_lt_zero.mpr (one_div_pos.mpr hr))
private lemma strictConvexOn_workTerm_Ioi {ak bk r : ℝ} (ha : 0 < ak) (hb : 0 < bk) (hr : 0 < r) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun z ↦ ak * invPowerOracleCost r (z / bk)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) (fun z hz ↦
    (hasDerivAt_workTerm ha hb hr hz).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]; intro x hx y hy hxy
  rw [(hasDerivAt_workTerm ha hb hr hx).deriv, (hasDerivAt_workTerm ha hb hr hy).deriv]
  exact strictMonoOn_workTerm_deriv ha hb hr hx hy hxy
private lemma workTerm_supporting_hyperplane {ak bk r x y : ℝ} (ha : 0 < ak) (hb : 0 < bk)
    (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    (-(1 / r) * (x / workScale ak bk r) ^ (-(r + 1) / r)) * (y - x) ≤
      ak * invPowerOracleCost r (y / bk) - ak * invPowerOracleCost r (x / bk) := by
  have hcvx := (strictConvexOn_workTerm_Ioi ha hb hr).convexOn
  have hd := hasDerivAt_workTerm ha hb hr hx
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl := hcvx.le_slope_of_hasDerivAt hx hy hlt hd
    rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
  · simp
  · have hsl := hcvx.slope_le_of_hasDerivAt hy hx hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

/-- Strict convexity of `workObjective a b (invPowerOracleCost r)` on $[\omega_{\min},
\omega_{\max}]^N$ when $a \succ 0$, $b \succ 0$, $r > 0$, and $\omega_{\min} > 0$. -/
theorem strictConvexOn_workObjective_invPowerOracleCost {N : ℕ} {a b : Fin N → ℝ}
    {r ωMin ωMax : ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin : 0 < ωMin) :
    StrictConvexOn ℝ {ω : Fin N → ℝ | ∀ k, ω k ∈ Set.Icc ωMin ωMax}
      (workObjective a b (invPowerOracleCost r)) := by
  refine ⟨fun _ h₁ _ h₂ _ _ ht₁ ht₂ ht k ↦ convex_Icc ωMin ωMax (h₁ k) (h₂ k) ht₁ ht₂ ht,
    fun ω₁ h₁ ω₂ h₂ hne t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  simp only [workObjective_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum
    (fun k _ ↦ (strictConvexOn_workTerm_Ioi (ha.pos k) (hb.pos k) hr).convexOn.2
      (lt_of_lt_of_le hMin (h₁ k).1) (lt_of_lt_of_le hMin (h₂ k).1) ht₁.le ht₂.le ht)
    ⟨k₀, Finset.mem_univ k₀, (strictConvexOn_workTerm_Ioi (ha.pos k₀) (hb.pos k₀) hr).2
      (lt_of_lt_of_le hMin (h₁ k₀).1) (lt_of_lt_of_le hMin (h₂ k₀).1) hk₀ ht₁ ht₂ ht⟩

/-- Uniqueness of optimal work schedules when $a, b \succ 0$, $r > 0$, and $\omega_{\min} > 0$. -/
theorem eq_of_isOptimalWorkSchedule {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ω₁ ω₂ : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin : 0 < ωMin)
    (hfeas₁ : ω₁ ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt₁ : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ω₁)
    (hfeas₂ : ω₂ ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt₂ : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ω₂) : ω₁ = ω₂ := by
  by_contra hne; have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  set mid := (1 / 2 : ℝ) • ω₁ + (1 / 2 : ℝ) • ω₂
  have hmid :=
    (convex_and_isCompact_workFeasibleSet ωBar ωMin ωMax).1 hfeas₁ hfeas₂ hhalf.le hhalf.le hs
  have hsc := (strictConvexOn_workObjective_invPowerOracleCost ha hb hr hMin).2
    (mem_workFeasibleSet_iff.mp hfeas₁).1 (mem_workFeasibleSet_iff.mp hfeas₂).1 hne hhalf hhalf hs
  simp only [smul_eq_mul] at hsc
  linarith [(isMinOn_iff.mp (isOptimalWorkSchedule_iff.mp hopt₁)) mid hmid,
    (isMinOn_iff.mp (isOptimalWorkSchedule_iff.mp hopt₂)) mid hmid]

/-- Existence and uniqueness of the optimal work schedule under $N > 0$, $a, b \succ 0$,
$r > 0$, $\omega_{\min} > 0$, and $\omega_{\min} \le \bar{\omega} / N \le \omega_{\max}$. -/
theorem existsUnique_isOptimalWorkSchedule {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin_pos : 0 < ωMin)
    (hMin_le : ωMin ≤ ωBar / (N : ℝ)) (hMax_ge : ωBar / (N : ℝ) ≤ ωMax) :
    ∃! ωStar, ωStar ∈ workFeasibleSet ωBar ωMin ωMax ∧
      IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar := by
  have hcont : ContinuousOn (workObjective a b (invPowerOracleCost r))
      (workFeasibleSet ωBar ωMin ωMax) := by
    rw [workObjective_def]; refine continuousOn_finsetSum _ fun k _ ω hω ↦ ?_
    exact (ContinuousAt.comp (f := fun p : Fin N → ℝ ↦ p k)
      (hasDerivAt_workTerm (ha.pos k) (hb.pos k) hr
        (lt_of_lt_of_le hMin_pos ((mem_workFeasibleSet_iff.mp hω).1 k).1)).continuousAt
      (continuous_apply k).continuousAt).continuousWithinAt
  obtain ⟨ωStar, hfeas, hmin⟩ :=
    (convex_and_isCompact_workFeasibleSet ωBar ωMin ωMax).2.exists_isMinOn
      ⟨_, const_mem_workFeasibleSet hN hMin_le hMax_ge⟩ hcont
  exact ⟨ωStar, ⟨hfeas, isOptimalWorkSchedule_iff.mpr hmin⟩, fun ω ⟨hω_feas, hω_opt⟩ ↦
    eq_of_isOptimalWorkSchedule ha hb hr hMin_pos hω_feas hω_opt hfeas
      (isOptimalWorkSchedule_iff.mpr hmin)⟩

/-- KKT clamped sufficiency: any feasible schedule $\omega^*$ of the clamped form
$\omega^*_k = \max(\omega_{\min}, \min(\omega_{\max}, \hat{\lambda} (a_k^r b_k)^{1/(r+1)}))$
with $\hat{\lambda} > 0$ satisfies `IsOptimalWorkSchedule`. -/
theorem isOptimalWorkSchedule_of_clamped {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax lamHat : ℝ}
    {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin : 0 < ωMin)
    (hlam : 0 < lamHat) (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hclamped : ∀ k, ωStar k = max ωMin (min ωMax (lamHat * (a k ^ r * b k) ^ (1 / (r + 1))))) :
    IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar := by
  rcases mem_workFeasibleSet_iff.mp hfeas with ⟨hboxStar, hsumStar⟩
  rw [isOptimalWorkSchedule_iff, isMinOn_iff]; intro ω hω
  rcases mem_workFeasibleSet_iff.mp hω with ⟨hbox, hsum⟩
  set μ := (1 / r) * lamHat ^ (-(r + 1) / r)
  have hexp : -(r + 1) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
  have hterm : ∀ k : Fin N, -μ * (ω k - ωStar k) ≤
      a k * invPowerOracleCost r (ω k / b k) - a k * invPowerOracleCost r (ωStar k / b k) := by
    intro k; have hc := workScale_pos (ha.pos k) (hb.pos k) r
    have hMM : ωMin ≤ ωMax := (hboxStar k).1.trans (hboxStar k).2
    have hωS_pos : 0 < ωStar k := lt_of_lt_of_le hMin (hboxStar k).1
    have hsupp := workTerm_supporting_hyperplane (ha.pos k) (hb.pos k) hr hωS_pos
      (lt_of_lt_of_le hMin (hbox k).1)
    set fk' := -(1 / r) * (ωStar k / workScale (a k) (b k) r) ^ (-(r + 1) / r)
    set uk := lamHat * workScale (a k) (b k) r
    have hk_eq : ωStar k = max ωMin (min ωMax uk) := hclamped k
    have hkkt : 0 ≤ (fk' + μ) * (ω k - ωStar k) := by
      rcases le_total uk ωMin with h_lo | h_gt
      · have hωS : ωStar k = ωMin := by
          rw [hk_eq, min_eq_right (h_lo.trans hMM), max_eq_left h_lo]
        have hrpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hlam
          ((le_div_iff₀ hc).mpr (hωS ▸ h_lo)) hexp.le) (one_div_pos.mpr hr).le
        exact mul_nonneg (by dsimp [fk', μ]; linarith) (by linarith [(hbox k).1, hωS])
      · rcases le_total ωMax uk with h_hi | h_lt
        · have hωS : ωStar k = ωMax := by rw [hk_eq, min_eq_left h_hi, max_eq_right hMM]
          have hrpow := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (div_pos hωS_pos hc)
              ((div_le_iff₀ hc).mpr (hωS ▸ h_hi)) hexp.le) (one_div_pos.mpr hr).le
          exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [fk', μ]; linarith)
            (by linarith [(hbox k).2, hωS])
        · have hdiv : ωStar k / workScale (a k) (b k) r = lamHat := by
            rw [hk_eq, min_eq_right h_lt, max_eq_right h_gt, mul_div_cancel_right₀ _ hc.ne']
          rw [show fk' + μ = 0 by dsimp [fk', μ]; rw [hdiv]; ring, zero_mul]
    linarith
  have hsum_ineq := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hsumStar, sub_self, mul_zero,
    ← workObjective_apply] at hsum_ineq
  linarith

private lemma pairwise_ratio_le_of_isOptimalWorkSchedule {N : ℕ} {a b : Fin N → ℝ}
    {r ωBar ωMin ωMax : ℝ} {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (hr : 0 < r) (hMin : 0 < ωMin) (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar) {k₁ k₂ : Fin N}
    (hk₁ : ωStar k₁ < ωMax) (hk₂ : ωMin < ωStar k₂) :
    ωStar k₂ / workScale (a k₂) (b k₂) r ≤ ωStar k₁ / workScale (a k₁) (b k₁) r := by
  by_cases hne : k₁ = k₂
  · subst hne; exact le_rfl
  · by_contra! hgt; rcases mem_workFeasibleSet_iff.mp hfeas with ⟨hbox, hsum⟩
    set c₁ := workScale (a k₁) (b k₁) r; set c₂ := workScale (a k₂) (b k₂) r
    have hc₁ := workScale_pos (ha.pos k₁) (hb.pos k₁) r
    have hc₂ := workScale_pos (ha.pos k₂) (hb.pos k₂) r
    have hden : 0 < c₁⁻¹ + c₂⁻¹ := add_pos (inv_pos.mpr hc₁) (inv_pos.mpr hc₂)
    set δ := (ωStar k₂ / c₂ - ωStar k₁ / c₁) / (2 * (c₁⁻¹ + c₂⁻¹))
    let t := min δ (min (ωMax - ωStar k₁) (ωStar k₂ - ωMin))
    have ht_pos : 0 < t := lt_min (div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two hden))
      (lt_min (sub_pos.mpr hk₁) (sub_pos.mpr hk₂))
    have ht_k₁ : t ≤ ωMax - ωStar k₁ := (min_le_right _ _).trans (min_le_left _ _)
    have ht_k₂ : t ≤ ωStar k₂ - ωMin := (min_le_right _ _).trans (min_le_right _ _)
    have hstep_lt : (ωStar k₁ + t) / c₁ < (ωStar k₂ - t) / c₂ := by
      have hmul := mul_le_mul_of_nonneg_right (min_le_left _ _ : t ≤ δ) hden.le
      dsimp [δ] at hmul; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hden.ne'] at hmul
      rw [add_div, sub_div, div_eq_mul_inv t c₁, div_eq_mul_inv t c₂]; linarith
    set ωPert : Fin N → ℝ :=
      fun k ↦ if k = k₁ then ωStar k₁ + t else if k = k₂ then ωStar k₂ - t else ωStar k
    have hsum_upd : ∀ h : Fin N → ℝ → ℝ, (∑ k, h k (ωPert k)) - ∑ k, h k (ωStar k) =
        (h k₁ (ωStar k₁ + t) - h k₁ (ωStar k₁)) + (h k₂ (ωStar k₂ - t) - h k₂ (ωStar k₂)) := by
      intro h; rw [← Finset.sum_sub_distrib]
      simp [Finset.sum_add_distrib, show ∀ k, h k (ωPert k) - h k (ωStar k) =
          (if k = k₁ then h k₁ (ωStar k₁ + t) - h k₁ (ωStar k₁) else 0) +
          (if k = k₂ then h k₂ (ωStar k₂ - t) - h k₂ (ωStar k₂) else 0) from fun k ↦ by
        by_cases h1 : k = k₁; · subst h1; simp [ωPert, hne]
        · by_cases h2 : k = k₂ <;> simp_all [ωPert]]
    have hPert_feas : ωPert ∈ workFeasibleSet ωBar ωMin ωMax := by
      refine mem_workFeasibleSet_iff.mpr ⟨fun k ↦ ?_, by linarith [hsum_upd (fun _ x ↦ x)]⟩
      by_cases h1 : k = k₁
      · subst h1; simpa [ωPert] using ⟨by linarith [(hbox k).1], by linarith⟩
      · by_cases h2 : k = k₂
        · subst h2; simpa [ωPert, h1] using ⟨by linarith, by linarith [(hbox k).2]⟩
        · simpa [ωPert, h1, h2] using hbox k
    have hx₁ : 0 < ωStar k₁ + t := by linarith [hMin, (hbox k₁).1]
    have hx₂ : 0 < ωStar k₂ - t := by linarith
    have hs₁ := workTerm_supporting_hyperplane (ha.pos k₁) (hb.pos k₁) hr hx₁
      (lt_of_lt_of_le hMin (hbox k₁).1)
    have hs₂ := workTerm_supporting_hyperplane (ha.pos k₂) (hb.pos k₂) hr hx₂ (lt_trans hMin hk₂)
    have hexp : -(r + 1) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
    have hmul_lt := mul_lt_mul_of_pos_right (mul_lt_mul_of_neg_left
      (Real.rpow_lt_rpow_of_neg (div_pos hx₁ hc₁) hstep_lt hexp)
      (neg_lt_zero.mpr (one_div_pos.mpr hr))) ht_pos
    have hdiff_obj := hsum_upd (fun k z ↦ a k * invPowerOracleCost r (z / b k))
    have hmin := (isMinOn_iff.mp (isOptimalWorkSchedule_iff.mp hopt)) ωPert hPert_feas
    simp only [workObjective_apply] at hmin; dsimp only [c₁, c₂] at hs₁ hs₂ hmul_lt; linarith

/-- Ranking consistency in product form: $a_{k_1}^r b_{k_1} \le a_{k_2}^r b_{k_2}$ implies
$\omega^*_{k_1} \le \omega^*_{k_2}$. -/
theorem le_of_isOptimalWorkSchedule_of_prod_le {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin : 0 < ωMin)
    (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar) {k₁ k₂ : Fin N}
    (hprod : a k₁ ^ r * b k₁ ≤ a k₂ ^ r * b k₂) : ωStar k₁ ≤ ωStar k₂ := by
  by_contra! hgt; have hbox := (mem_workFeasibleSet_iff.mp hfeas).1
  have hc₁ := workScale_pos (ha.pos k₁) (hb.pos k₁) r
  have hc₂ := workScale_pos (ha.pos k₂) (hb.pos k₂) r
  have hc_le : workScale (a k₁) (b k₁) r ≤ workScale (a k₂) (b k₂) r := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (ha.le k₁) r) (hb.le k₁)) hprod (by positivity)
  have hmul₁ := (div_le_div_iff₀ hc₁ hc₂).mp (pairwise_ratio_le_of_isOptimalWorkSchedule ha hb hr
    hMin hfeas hopt (lt_of_lt_of_le hgt (hbox k₁).2) (lt_of_le_of_lt (hbox k₂).1 hgt))
  exact hgt.not_ge (le_of_mul_le_mul_right
    (hmul₁.trans (mul_le_mul_of_nonneg_left hc_le (lt_of_lt_of_le hMin (hbox k₂).1).le)) hc₂)
/-- Ranking consistency in inverse-product form: $(a_{k_2}^r b_{k_2})^{-1} \le
(a_{k_1}^r b_{k_1})^{-1}$ implies $\omega^*_{k_1} \le \omega^*_{k_2}$. -/
theorem le_of_isOptimalWorkSchedule_of_inv_ge {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin : 0 < ωMin)
    (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar) {k₁ k₂ : Fin N}
    (hinv : (a k₂ ^ r * b k₂)⁻¹ ≤ (a k₁ ^ r * b k₁)⁻¹) : ωStar k₁ ≤ ωStar k₂ :=
  le_of_isOptimalWorkSchedule_of_prod_le ha hb hr hMin hfeas hopt ((inv_le_inv₀
    (mul_pos (Real.rpow_pos_of_pos (ha.pos k₂) r) (hb.pos k₂))
    (mul_pos (Real.rpow_pos_of_pos (ha.pos k₁) r) (hb.pos k₁))).mp hinv)
/-- Equal weighted impact-cost products force equal optimal work entries. -/
theorem eq_of_isOptimalWorkSchedule_of_prod_eq {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin : 0 < ωMin)
    (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar) {k₁ k₂ : Fin N}
    (hprod : a k₁ ^ r * b k₁ = a k₂ ^ r * b k₂) : ωStar k₁ = ωStar k₂ :=
  le_antisymm (le_of_isOptimalWorkSchedule_of_prod_le ha hb hr hMin hfeas hopt hprod.le)
    (le_of_isOptimalWorkSchedule_of_prod_le ha hb hr hMin hfeas hopt hprod.ge)
/-- Descending-rank permutation $\rho$ of $(a_k^r b_k)^{-1}$ sorts $\omega^*$ nondecreasingly. -/
theorem monotone_optimalWorkSchedule_comp_symm {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ωStar : Fin N → ℝ} {ρ : Equiv.Perm (Fin N)} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (hr : 0 < r) (hMin : 0 < ωMin) (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar)
    (hρ : IsDescendingRank (fun k ↦ (a k ^ r * b k)⁻¹) ρ) :
    Monotone (fun j : Fin N ↦ ωStar (ρ.symm j)) :=
  fun _ _ hj ↦ le_of_isOptimalWorkSchedule_of_inv_ge ha hb hr hMin hfeas hopt
    ((isDescendingRank_iff.mp hρ) hj)
/-- KKT interior-anchor clamped necessity: if $\omega^*_{k_0} \in (\omega_{\min}, \omega_{\max})$,
then $\hat{\lambda} = \omega^*_{k_0} / (a_{k_0}^r b_{k_0})^{1/(r+1)} > 0$ clamps all entries. -/
theorem eq_clamped_of_isOptimalWorkSchedule_of_mem_Ioo {N : ℕ} {a b : Fin N → ℝ}
    {r ωBar ωMin ωMax : ℝ} {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b)
    (hr : 0 < r) (hMin : 0 < ωMin) (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar)
    {k₀ : Fin N} (hk₀ : ωStar k₀ ∈ Set.Ioo ωMin ωMax) :
    0 < ωStar k₀ / (a k₀ ^ r * b k₀) ^ (1 / (r + 1)) ∧
      ∀ k, ωStar k = max ωMin (min ωMax ((ωStar k₀ / (a k₀ ^ r * b k₀) ^ (1 / (r + 1))) *
        (a k ^ r * b k) ^ (1 / (r + 1)))) := by
  refine ⟨div_pos (lt_trans hMin hk₀.1) (workScale_pos (ha.pos k₀) (hb.pos k₀) r), fun k ↦ ?_⟩
  have hbox := (mem_workFeasibleSet_iff.mp hfeas).1 k; have hMM := lt_trans hk₀.1 hk₀.2
  have hc := workScale_pos (ha.pos k) (hb.pos k) r
  change ωStar k =
    max ωMin (min ωMax ((ωStar k₀ / workScale (a k₀) (b k₀) r) * workScale (a k) (b k) r))
  rcases eq_or_lt_of_le hbox.1 with h_min | h_gt
  · have hmul : (ωStar k₀ / workScale (a k₀) (b k₀) r) * workScale (a k) (b k) r ≤ ωMin :=
      h_min ▸ (le_div_iff₀ hc).mp (pairwise_ratio_le_of_isOptimalWorkSchedule ha hb hr hMin
        hfeas hopt (h_min ▸ hMM) hk₀.1)
    rw [min_eq_right (hmul.trans hMM.le), max_eq_left hmul, h_min]
  · rcases eq_or_lt_of_le hbox.2 with h_max | h_lt
    · have hmul : ωMax ≤ (ωStar k₀ / workScale (a k₀) (b k₀) r) * workScale (a k) (b k) r :=
        h_max ▸ (div_le_iff₀ hc).mp (pairwise_ratio_le_of_isOptimalWorkSchedule ha hb hr hMin
          hfeas hopt hk₀.2 (h_max.symm ▸ hMM))
      rw [min_eq_left hmul, max_eq_right hMM.le, h_max]
    · have heq := le_antisymm
        (pairwise_ratio_le_of_isOptimalWorkSchedule ha hb hr hMin hfeas hopt h_lt hk₀.1)
        (pairwise_ratio_le_of_isOptimalWorkSchedule ha hb hr hMin hfeas hopt hk₀.2 h_gt)
      rw [heq, div_mul_cancel₀ _ hc.ne', min_eq_right h_lt.le, max_eq_right h_gt.le]
/-! ### 2. Closed-Form Unclamped Work Schedule and Power-Exponent Asymptotics -/
/-- Closed-form unclamped work schedule
$\mathring{\omega}_k = \bar{\omega} (b_k a_k^r)^{1/(r+1)} / \sum_j (b_j a_j^r)^{1/(r+1)}$. -/
noncomputable def unclampedWorkSchedule {N : ℕ} (a b : Fin N → ℝ) (r ωBar : ℝ) (k : Fin N) : ℝ :=
  ωBar * (b k * a k ^ r) ^ (1 / (r + 1)) / ∑ j, (b j * a j ^ r) ^ (1 / (r + 1))
theorem unclampedWorkSchedule_def {N : ℕ} (a b : Fin N → ℝ) (r ωBar : ℝ) :
    unclampedWorkSchedule a b r ωBar = fun k ↦
      ωBar * (b k * a k ^ r) ^ (1 / (r + 1)) / ∑ j, (b j * a j ^ r) ^ (1 / (r + 1)) := by rfl
@[simp, grind =]
theorem unclampedWorkSchedule_apply {N : ℕ} (a b : Fin N → ℝ) (r ωBar : ℝ) (k : Fin N) :
    unclampedWorkSchedule a b r ωBar k =
      ωBar * (b k * a k ^ r) ^ (1 / (r + 1)) / ∑ j, (b j * a j ^ r) ^ (1 / (r + 1)) := by rfl
/-- Box-feasible `unclampedWorkSchedule` is feasible and globally optimal. -/
theorem isOptimalWorkSchedule_unclampedWorkSchedule {N : ℕ} {a b : Fin N → ℝ}
    {r ωBar ωMin ωMax : ℝ} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r)
    (hMin_pos : 0 < ωMin) (hbox : ∀ k, unclampedWorkSchedule a b r ωBar k ∈ Set.Icc ωMin ωMax) :
    unclampedWorkSchedule a b r ωBar ∈ workFeasibleSet ωBar ωMin ωMax ∧
      IsOptimalWorkSchedule a b r ωBar ωMin ωMax (unclampedWorkSchedule a b r ωBar) := by
  let k₀ : Fin N := ⟨0, hN⟩; set S := ∑ j, (b j * a j ^ r) ^ (1 / (r + 1))
  have hterm : ∀ j : Fin N, 0 < (b j * a j ^ r) ^ (1 / (r + 1)) := fun j ↦
    Real.rpow_pos_of_pos (mul_pos (hb.pos j) (Real.rpow_pos_of_pos (ha.pos j) r)) _
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hterm j) ⟨k₀, Finset.mem_univ k₀⟩
  have hfeas : unclampedWorkSchedule a b r ωBar ∈ workFeasibleSet ωBar ωMin ωMax :=
    mem_workFeasibleSet_iff.mpr ⟨hbox, by
      simp only [unclampedWorkSchedule_apply, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_inv_cancel_right₀ hS_pos.ne' ωBar⟩
  have hωBar_pos : 0 < ωBar := pos_of_mul_pos_left
    ((div_pos_iff_of_pos_right hS_pos).mp (lt_of_lt_of_le hMin_pos (hbox k₀).1)) (hterm k₀).le
  refine ⟨hfeas, isOptimalWorkSchedule_of_clamped ha hb hr hMin_pos (div_pos hωBar_pos hS_pos)
    hfeas fun k ↦ ?_⟩
  rw [show (ωBar / S) * (a k ^ r * b k) ^ (1 / (r + 1)) = unclampedWorkSchedule a b r ωBar k by
    rw [unclampedWorkSchedule_apply, mul_comm (b k) (a k ^ r), div_mul_eq_mul_div],
    min_eq_right (hbox k).2, max_eq_right (hbox k).1]

/-- Box-feasibility characterization of optimality for `unclampedWorkSchedule` ($r > 0$). -/
theorem isOptimalWorkSchedule_unclampedWorkSchedule_iff {N : ℕ} {a b : Fin N → ℝ}
    {r ωBar ωMin ωMax : ℝ} (hN : 0 < N) (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r)
    (hMin_pos : 0 < ωMin) :
    (unclampedWorkSchedule a b r ωBar ∈ workFeasibleSet ωBar ωMin ωMax ∧
        IsOptimalWorkSchedule a b r ωBar ωMin ωMax (unclampedWorkSchedule a b r ωBar)) ↔
      ∀ k, unclampedWorkSchedule a b r ωBar k ∈ Set.Icc ωMin ωMax :=
  ⟨fun h ↦ (mem_workFeasibleSet_iff.mp h.1).1,
    isOptimalWorkSchedule_unclampedWorkSchedule hN ha hb hr hMin_pos⟩

/-- Entrywise limit $\bar{\omega} b_k / \sum_j b_j$ of `unclampedWorkSchedule` as $r \to 0^+$. -/
theorem tendsto_unclampedWorkSchedule_nhdsWithin_zero {N : ℕ} {a b : Fin N → ℝ}
    (ha : CoordLt 0 a) (hb : CoordLt 0 b) (ωBar : ℝ) (k : Fin N) :
    Filter.Tendsto (fun r ↦ unclampedWorkSchedule a b r ωBar k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ωBar * b k / ∑ j, b j)) := by
  have hterm : ∀ j : Fin N, Filter.Tendsto (fun r : ℝ ↦ (b j * a j ^ r) ^ (1 / (r + 1)))
      (nhds 0) (nhds (b j)) := fun j ↦ by
    have ha_lim : Filter.Tendsto (fun r : ℝ ↦ a j ^ r) (nhds 0) (nhds 1) := by
      simpa using (Real.continuous_const_rpow (ha.pos j).ne').continuousAt.tendsto (x := (0 : ℝ))
    have hexp : Filter.Tendsto (fun r : ℝ ↦ 1 / (r + 1)) (nhds 0) (nhds (1 / ((0 : ℝ) + 1))) :=
      tendsto_const_nhds.div (Filter.tendsto_id.add tendsto_const_nhds) (by norm_num)
    rw [show (1 : ℝ) / ((0 : ℝ) + 1) = 1 by norm_num] at hexp
    simpa using (show Filter.Tendsto (fun r : ℝ ↦ b j * a j ^ r) (nhds 0) (nhds (b j)) by
      simpa using tendsto_const_nhds.mul ha_lim).rpow hexp (Or.inl (hb.pos j).ne')
  have hsum_pos : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb.pos j) ⟨k, Finset.mem_univ k⟩
  exact (Filter.Tendsto.div (tendsto_const_nhds.mul (hterm k))
    (tendsto_finsetSum Finset.univ fun j _ ↦ hterm j) hsum_pos.ne').mono_left nhdsWithin_le_nhds

/-- Entrywise limit $\bar{\omega} a_k / \sum_j a_j$ of `unclampedWorkSchedule` as
$r \to +\infty$. -/
theorem tendsto_unclampedWorkSchedule_atTop {N : ℕ} {a b : Fin N → ℝ}
    (ha : CoordLt 0 a) (hb : CoordLt 0 b) (ωBar : ℝ) (k : Fin N) :
    Filter.Tendsto (fun r ↦ unclampedWorkSchedule a b r ωBar k)
      Filter.atTop (nhds (ωBar * a k / ∑ j, a j)) := by
  have hinv : Filter.Tendsto (fun r : ℝ ↦ 1 / (r + 1)) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)).congr
      fun r ↦ (one_div (r + 1)).symm
  have hsub : Filter.Tendsto (fun r : ℝ ↦ 1 - 1 / (r + 1)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hterm : ∀ j : Fin N, Filter.Tendsto (fun r : ℝ ↦ (b j * a j ^ r) ^ (1 / (r + 1)))
      Filter.atTop (nhds (a j)) := fun j ↦ by
    have hb_lim := ((Real.continuous_const_rpow (hb.pos j).ne').tendsto 0).comp hinv
    have ha_lim := ((Real.continuous_const_rpow (ha.pos j).ne').tendsto 1).comp hsub
    rw [Real.rpow_zero] at hb_lim; rw [Real.rpow_one] at ha_lim
    refine (show Filter.Tendsto (fun r : ℝ ↦ b j ^ (1 / (r + 1)) * a j ^ (1 - 1 / (r + 1)))
      Filter.atTop (nhds (a j)) by simpa using hb_lim.mul ha_lim).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    have hr1 : r + 1 ≠ 0 := by linarith
    rw [Real.mul_rpow (hb.le j) (Real.rpow_nonneg (ha.le j) r), ← Real.rpow_mul (ha.le j),
      show r * (1 / (r + 1)) = 1 - 1 / (r + 1) by field_simp [hr1]; ring]
  have hsum_pos : 0 < ∑ j, a j := Finset.sum_pos (fun j _ ↦ ha.pos j) ⟨k, Finset.mem_univ k⟩
  exact (tendsto_const_nhds.mul (hterm k)).div
    (tendsto_finsetSum Finset.univ fun j _ ↦ hterm j) hsum_pos.ne'

/-! ### 3. Closed-Form Piecewise Work Schedule with Cutoffs -/
/-- Closed-form positive work multiplier
$\hat{\lambda} = (\bar{\omega} - N_\oplus \omega_{\min} - N_\ominus \omega_{\max}) /
\sum_{k \in \mathcal{T}} (a_k^r b_k)^{1/(r+1)}$. -/
noncomputable def cutoffWorkMultiplier {N : ℕ} (a b : Fin N → ℝ) (r ωBar ωMin ωMax : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) : ℝ :=
  (ωBar - (Nplus : ℝ) * ωMin - (Nminus : ℝ) * ωMax) /
    ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1))
theorem cutoffWorkMultiplier_def {N : ℕ} (a b : Fin N → ℝ) (r ωBar ωMin ωMax : ℝ)
    (ρ : Equiv.Perm (Fin N)) :
    cutoffWorkMultiplier a b r ωBar ωMin ωMax ρ = fun (Nplus Nminus : ℕ) ↦
      (ωBar - (Nplus : ℝ) * ωMin - (Nminus : ℝ) * ωMax) /
        ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1)) := by rfl
@[simp, grind =]
theorem cutoffWorkMultiplier_apply {N : ℕ} (a b : Fin N → ℝ) (r ωBar ωMin ωMax : ℝ)
    (ρ : Equiv.Perm (Fin N)) (Nplus Nminus : ℕ) :
    cutoffWorkMultiplier a b r ωBar ωMin ωMax ρ Nplus Nminus =
      (ωBar - (Nplus : ℝ) * ωMin - (Nminus : ℝ) * ωMax) /
        ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1)) := by rfl

/-- Closed-form cutoff theorem for the work-controlled master problem under $h_r$ ($r > 0$):
there exist $N_\oplus, N_\ominus < N$ with $N_\oplus + N_\ominus < N$ and $\hat{\lambda} =
\mathrm{cutoffWorkMultiplier} > 0$ such that `piecewiseWorkSchedule` is feasible and optimal. -/
theorem exists_cutoff_optimalWorkSchedule_powerOracleCost {N : ℕ} {a b : Fin N → ℝ}
    {r ωBar ωMin ωMax : ℝ} {ρ : Equiv.Perm (Fin N)} (hN : 0 < N) (ha : CoordLt 0 a)
    (hb : CoordLt 0 b) (hr : 0 < r) (hMin_pos : 0 < ωMin)
    (hMin_lt : ωMin < ωBar / (N : ℝ)) (hMax_gt : ωBar / (N : ℝ) < ωMax)
    (hρ : IsDescendingRank (fun k ↦ (a k ^ r * b k)⁻¹) ρ) :
    ∃ (Nplus Nminus : ℕ) (lamHat : ℝ),
      Nplus < N ∧ Nminus < N ∧ Nplus + Nminus < N ∧ 0 < lamHat ∧
      lamHat = cutoffWorkMultiplier a b r ωBar ωMin ωMax ρ Nplus Nminus ∧
      piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat ∈
        workFeasibleSet ωBar ωMin ωMax ∧
      IsOptimalWorkSchedule a b r ωBar ωMin ωMax
        (piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat) := by
  obtain ⟨ωStar, ⟨hfeas, hopt⟩, _⟩ :=
    existsUnique_isOptimalWorkSchedule hN ha hb hr hMin_pos hMin_lt.le hMax_gt.le
  rcases mem_workFeasibleSet_iff.mp hfeas with ⟨hbox, hsum⟩
  have hMM := lt_trans hMin_lt hMax_gt; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hv_mono := monotone_optimalWorkSchedule_comp_symm ha hb hr hMin_pos hfeas hopt hρ
  set Smin := Finset.univ.filter (fun k : Fin N ↦ ωStar k = ωMin)
  set Smax := Finset.univ.filter (fun k : Fin N ↦ ωStar k = ωMax)
  set nPlus := Smin.card; set nMinus := Smax.card
  have hSmin : Smin = upperCutoffSet ρ nPlus := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_)
      (by rw [card_upperCutoffSet ρ ((Finset.card_le_univ Smin).trans_eq (Fintype.card_fin N))])
    have hle := Finset.card_le_card (s := Finset.univ.filter (fun i : Fin N ↦ ρ i ≤ ρ k))
      (t := Smin) fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm
        (by simpa [(Finset.mem_filter.mp hk).2] using hv_mono (Finset.mem_filter.mp hi).2)
        (hbox i).1⟩
    rw [card_filter_le_perm_eq] at hle; exact mem_upperCutoffSet_iff.mpr (by omega)
  have hSmax : Smax = lowerCutoffSet ρ nMinus := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_)
      (by rw [card_lowerCutoffSet ρ ((Finset.card_le_univ Smax).trans_eq (Fintype.card_fin N))])
    have hle := Finset.card_le_card (s := Finset.Ici (ρ k)) (t := Smax.map ρ.toEmbedding)
      fun j hj ↦ Finset.mem_map.mpr ⟨ρ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_antisymm (hbox (ρ.symm j)).2
          (by simpa [(Finset.mem_filter.mp hk).2] using hv_mono (Finset.mem_Ici.mp hj))⟩,
        by simp⟩
    rw [Fin.card_Ici, Finset.card_map] at hle; have := (ρ k).isLt
    exact mem_lowerCutoffSet_iff.mpr (by omega)
  have hmem_min : ∀ {k : Fin N}, k ∈ upperCutoffSet ρ nPlus ↔ ωStar k = ωMin := fun {k} ↦ by
    rw [← hSmin, Finset.mem_filter]; simp
  have hmem_max : ∀ {k : Fin N}, k ∈ lowerCutoffSet ρ nMinus ↔ ωStar k = ωMax := fun {k} ↦ by
    rw [← hSmax, Finset.mem_filter]; simp
  have hn_sum_le : nPlus + nMinus ≤ N := by
    have hc := Finset.card_le_univ (Smin ∪ Smax)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      linarith [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]),
      Fintype.card_fin] at hc
  have hnPlus_lt : nPlus < N := lt_of_le_of_ne (by omega) fun heq ↦ by
    have hc : ∀ k : Fin N, ωStar k = ωMin :=
      fun k ↦ hmem_min.mp (mem_upperCutoffSet_iff.mpr (by have := (ρ k).isLt; omega))
    have : ∑ k : Fin N, ωStar k = (N : ℝ) * ωMin := by simp [hc]
    linarith [(lt_div_iff₀ hN_pos).mp hMin_lt]
  have hnMinus_lt : nMinus < N := lt_of_le_of_ne (by omega) fun heq ↦ by
    have hc : ∀ k : Fin N, ωStar k = ωMax :=
      fun k ↦ hmem_max.mp (mem_lowerCutoffSet_iff.mpr (by omega))
    have : ∑ k : Fin N, ωStar k = (N : ℝ) * ωMax := by simp [hc]
    linarith [(div_lt_iff₀ hN_pos).mp hMax_gt]
  have hex : ∃ (Nplus Nminus : ℕ) (lamHat : ℝ),
      Nplus < N ∧ Nminus < N ∧ Nplus + Nminus < N ∧ 0 < lamHat ∧
      (∀ k ∈ upperCutoffSet ρ Nplus, ωStar k = ωMin) ∧
      (∀ k ∈ transientSet ρ Nplus Nminus, ωStar k = lamHat * (a k ^ r * b k) ^ (1 / (r + 1))) ∧
      (∀ k ∈ lowerCutoffSet ρ Nminus, ωStar k = ωMax) := by
    rcases lt_or_eq_of_le hn_sum_le with hlt_N | heq_N
    · have htr_Ioo : ∀ {k : Fin N}, k ∈ transientSet ρ nPlus nMinus →
          ωStar k ∈ Set.Ioo ωMin ωMax := fun {k} hk ↦
        ⟨lt_of_le_of_ne (hbox k).1 fun h ↦ Finset.disjoint_right.mp
          (disjoint_upperCutoffSet_transientSet ρ _ _) hk (hmem_min.mpr h.symm),
         lt_of_le_of_ne (hbox k).2 fun h ↦ Finset.disjoint_left.mp
          (disjoint_transientSet_lowerCutoffSet ρ _ _) hk (hmem_max.mpr h)⟩
      obtain ⟨k₀, hk₀_mem⟩ := transientSet_nonempty ρ hlt_N
      obtain ⟨hlam_pos, hclamped⟩ := eq_clamped_of_isOptimalWorkSchedule_of_mem_Ioo ha hb hr
        hMin_pos hfeas hopt (htr_Ioo hk₀_mem)
      refine ⟨nPlus, nMinus, ωStar k₀ / (a k₀ ^ r * b k₀) ^ (1 / (r + 1)), hnPlus_lt,
        hnMinus_lt, hlt_N, hlam_pos, fun _ hk ↦ hmem_min.mp hk, fun k hk ↦ ?_,
        fun _ hk ↦ hmem_max.mp hk⟩
      have hk_Ioo := htr_Ioo hk; have hcl := hclamped k
      set uk := (ωStar k₀ / (a k₀ ^ r * b k₀) ^ (1 / (r + 1))) * (a k ^ r * b k) ^ (1 / (r + 1))
      have h_gt : ωMin < uk := by
        by_contra! hle; rw [min_eq_right (hle.trans hMM.le), max_eq_left hle] at hcl
        exact hk_Ioo.1.ne' hcl
      have h_lt : uk < ωMax := by
        by_contra! hge; rw [min_eq_left hge, max_eq_right hMM.le] at hcl; exact hk_Ioo.2.ne hcl
      rwa [min_eq_right h_lt.le, max_eq_right h_gt.le] at hcl
    · let k₀ : Fin N := ρ.symm ⟨nPlus, hnPlus_lt⟩
      have hk₀_rank : (ρ k₀ : ℕ) = nPlus := by simp [k₀]
      have hc₀ : 0 < (a k₀ ^ r * b k₀) ^ (1 / (r + 1)) :=
        workScale_pos (ha.pos k₀) (hb.pos k₀) r
      refine ⟨nPlus, nMinus - 1, ωMax / (a k₀ ^ r * b k₀) ^ (1 / (r + 1)), hnPlus_lt, by omega,
        by omega, div_pos (lt_trans hMin_pos hMM) hc₀, fun _ hk ↦ hmem_min.mp hk,
        fun k hk ↦ ?_, fun k hk ↦ hmem_max.mp (mem_lowerCutoffSet_iff.mpr
          (by have := mem_lowerCutoffSet_iff.mp hk; omega))⟩
      have hk_eq : k = k₀ := ρ.injective (Fin.ext
        (by have := mem_transientSet_iff.mp hk; rw [hk₀_rank]; omega))
      subst hk_eq; rw [div_mul_cancel₀ _ hc₀.ne']
      exact hmem_max.mp (mem_lowerCutoffSet_iff.mpr (by rw [hk₀_rank]; omega))
  obtain ⟨Nplus, Nminus, lamHat, hNp, hNm, hsum_lt, hlam_pos, h_up, h_tr, h_lo⟩ := hex
  have hpw_eq : piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat = ωStar := by
    ext k; have huniv := Finset.mem_univ k
    rw [← upperCutoffSet_union_transientSet_union_lowerCutoffSet ρ Nplus Nminus] at huniv
    rcases Finset.mem_union.mp huniv with hk_ut | hk_lo
    · rcases Finset.mem_union.mp hk_ut with hk_up | hk_tr
      · rw [piecewiseWorkSchedule_of_mem_upperCutoffSet _ _ _ _ _ _ _ _ _ hk_up, h_up k hk_up]
      · rw [piecewiseWorkSchedule_of_mem_transientSet _ _ _ _ _ _ _ _ _ hk_tr, h_tr k hk_tr]
    · rw [piecewiseWorkSchedule_of_mem_lowerCutoffSet _ _ _ _ _ _ hsum_lt.le _ hk_lo,
        h_lo k hk_lo]
  have hlam_eq : lamHat = cutoffWorkMultiplier a b r ωBar ωMin ωMax ρ Nplus Nminus := by
    have hdecomp := sum_univ_eq_sum_cutoff_partition ρ hsum_lt.le ωStar
    rw [hsum, Finset.sum_congr rfl h_up, Finset.sum_const, card_upperCutoffSet ρ hNp.le,
      nsmul_eq_mul, Finset.sum_congr rfl h_lo, Finset.sum_const, card_lowerCutoffSet ρ hNm.le,
      nsmul_eq_mul, Finset.sum_congr rfl h_tr, ← Finset.mul_sum] at hdecomp
    have hden : 0 < ∑ k ∈ transientSet ρ Nplus Nminus, (a k ^ r * b k) ^ (1 / (r + 1)) :=
      Finset.sum_pos (fun k _ ↦ workScale_pos (ha.pos k) (hb.pos k) r)
        (transientSet_nonempty ρ hsum_lt)
    rw [cutoffWorkMultiplier_apply, eq_div_iff hden.ne']; linarith
  exact ⟨Nplus, Nminus, lamHat, hNp, hNm, hsum_lt, hlam_pos, hlam_eq,
    hpw_eq ▸ hfeas, hpw_eq ▸ hopt⟩
/-! ### 4. Online Work Recursion, Boundary Counterexample, and Nontrivial Cutoff Witness -/
/-- Online work recursion from an interior anchor
$\omega^*_k \in (\omega_{\min}, \omega_{\max})$. -/
theorem optimalWorkSchedule_online_recursion {N : ℕ} {a b : Fin N → ℝ} {r ωBar ωMin ωMax : ℝ}
    {ωStar : Fin N → ℝ} (ha : CoordLt 0 a) (hb : CoordLt 0 b) (hr : 0 < r) (hMin_pos : 0 < ωMin)
    (hfeas : ωStar ∈ workFeasibleSet ωBar ωMin ωMax)
    (hopt : IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar)
    {k : Fin N} (hk : ωStar k ∈ Set.Ioo ωMin ωMax) (kHat : Fin N) :
    ωStar kHat = max ωMin (min ωMax
      (((b kHat * a kHat ^ r) / (b k * a k ^ r)) ^ (1 / (r + 1)) * ωStar k)) := by
  obtain ⟨_, hclamped⟩ :=
    eq_clamped_of_isOptimalWorkSchedule_of_mem_Ioo ha hb hr hMin_pos hfeas hopt hk
  rw [hclamped kHat]; congr 2
  rw [Real.div_rpow (mul_nonneg (hb.le kHat) (Real.rpow_nonneg (ha.le kHat) r))
    (mul_nonneg (hb.le k) (Real.rpow_nonneg (ha.le k) r)),
    mul_comm (b kHat) (a kHat ^ r), mul_comm (b k) (a k ^ r)]; ring
private lemma rpow_half_of_sq {x y : ℝ} (hy : 0 ≤ y) (hsq : y ^ 2 = x) : x ^ (1 / 2 : ℝ) = y := by
  rw [← hsq, ← Real.rpow_natCast y 2, ← Real.rpow_mul hy]; norm_num
private lemma fin3_clamped_optimal {y₂ ωMax : ℝ} (hy₂ : 0 < y₂) (hMax : 3 / 2 ≤ ωMax)
    (hcl₂ : min ωMax y₂ = 3 / 2) :
    CoordLt 0 ![1 / 16, 1, y₂ ^ 2] ∧ CoordLt 0 (![1, 1, 1] : Fin 3 → ℝ) ∧
      (![1 / 2, 1, 3 / 2] : Fin 3 → ℝ) ∈ workFeasibleSet 3 (1 / 2) ωMax ∧
      IsOptimalWorkSchedule ![1 / 16, 1, y₂ ^ 2] ![1, 1, 1] 1 3 (1 / 2) ωMax
        ![1 / 2, 1, 3 / 2] := by
  set a : Fin 3 → ℝ := ![1 / 16, 1, y₂ ^ 2]; set b : Fin 3 → ℝ := ![1, 1, 1]
  set ωStar : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
  have ha : CoordLt 0 a := coordLt_iff.mpr fun i ↦ by
    fin_cases i <;> [norm_num [a]; norm_num [a]; simpa [a] using pow_pos hy₂ 2]
  have hb : CoordLt 0 b := coordLt_iff.mpr fun i ↦ by fin_cases i <;> simp [b]
  have hfeas : ωStar ∈ workFeasibleSet 3 (1 / 2) ωMax := mem_workFeasibleSet_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> exact ⟨by norm_num [ωStar], by simp [ωStar]; linarith⟩,
      by simp [Fin.sum_univ_three, ωStar]; norm_num⟩
  refine ⟨ha, hb, hfeas, isOptimalWorkSchedule_of_clamped ha hb zero_lt_one (by norm_num)
    zero_lt_one hfeas fun i ↦ ?_⟩
  have hexp : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  fin_cases i
  · simp only [a, b, ωStar, Fin.zero_eta, Matrix.cons_val_zero, Real.rpow_one, mul_one, one_mul,
      hexp, rpow_half_of_sq (x := 1 / 16) (y := 1 / 4) (by norm_num) (by norm_num)]
    rw [min_eq_right (by linarith), max_eq_left (by norm_num)]
  · simp only [a, b, ωStar, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Real.rpow_one,
      mul_one, hexp, Real.one_rpow]; rw [min_eq_right (by linarith), max_eq_right (by norm_num)]
  · simp only [a, b, ωStar, Fin.reduceFinMk, Matrix.cons_val, Real.rpow_one, mul_one, one_mul,
      hexp, rpow_half_of_sq hy₂.le rfl, hcl₂, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)]

/-- Genuine-carrier counterexample showing that when $\omega^*_k$ lies on the boundary of
$[\omega_{\min}, \omega_{\max}]$, the online work recursion can fail. -/
theorem exists_counterexample_boundary_work_recursion :
    ∃ (a b : Fin 3 → ℝ) (r ωBar ωMin ωMax : ℝ) (ωStar : Fin 3 → ℝ) (k kHat : Fin 3),
      CoordLt 0 a ∧ CoordLt 0 b ∧ 0 < r ∧ 0 < ωMin ∧
      ωMin < ωBar / (3 : ℝ) ∧ ωBar / (3 : ℝ) < ωMax ∧
      ωStar ∈ workFeasibleSet ωBar ωMin ωMax ∧
      IsOptimalWorkSchedule a b r ωBar ωMin ωMax ωStar ∧ ωStar k ∈ Set.Icc ωMin ωMax ∧
      ωStar kHat ≠ max ωMin (min ωMax
        (((b kHat * a kHat ^ r) / (b k * a k ^ r)) ^ (1 / (r + 1)) * ωStar k)) := by
  obtain ⟨ha, hb, hfeas, hopt⟩ :=
    fin3_clamped_optimal (y₂ := 3 / 2) (ωMax := 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨![1 / 16, 1, (3 / 2 : ℝ) ^ 2], ![1, 1, 1], 1, 3, 1 / 2, 2, ![1 / 2, 1, 3 / 2], 0, 1,
    ha, hb, zero_lt_one, by norm_num, by norm_num, by norm_num, hfeas, hopt, by norm_num, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one, one_mul]
  rw [show (1 : ℝ) / (1 / 16) = 16 by norm_num, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num,
    rpow_half_of_sq (x := 16) (y := 4) (by norm_num) (by norm_num)]; norm_num

/-- Non-vacuity and two-sided active-cutoff witness ($N = 3$, $N_\oplus = N_\ominus = 1$). -/
theorem exists_nontrivial_cutoff_optimalWorkSchedule :
    ∃ (a b : Fin 3 → ℝ) (r ωBar ωMin ωMax : ℝ) (ρ : Equiv.Perm (Fin 3))
        (Nplus Nminus : ℕ) (lamHat : ℝ),
      CoordLt 0 a ∧ CoordLt 0 b ∧ 0 < r ∧ 0 < ωMin ∧
      ωMin < ωBar / (3 : ℝ) ∧ ωBar / (3 : ℝ) < ωMax ∧
      IsDescendingRank (fun k ↦ (a k ^ r * b k)⁻¹) ρ ∧
      0 < Nplus ∧ 0 < Nminus ∧ Nplus + Nminus < 3 ∧ 0 < lamHat ∧
      lamHat = cutoffWorkMultiplier a b r ωBar ωMin ωMax ρ Nplus Nminus ∧
      piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat ∈
        workFeasibleSet ωBar ωMin ωMax ∧
      IsOptimalWorkSchedule a b r ωBar ωMin ωMax
        (piecewiseWorkSchedule a b r ωMin ωMax ρ Nplus Nminus lamHat) := by
  obtain ⟨ha, hb, hfeas, hopt⟩ :=
    fin3_clamped_optimal (y₂ := 2) (ωMax := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  set a : Fin 3 → ℝ := ![1 / 16, 1, (2 : ℝ) ^ 2]; set b : Fin 3 → ℝ := ![1, 1, 1]
  have hρ : IsDescendingRank (fun k ↦ (a k ^ (1 : ℝ) * b k)⁻¹) (Equiv.refl (Fin 3)) := by
    rw [isDescendingRank_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a, b] <;> norm_num
  have htr : transientSet (Equiv.refl (Fin 3)) 1 1 = {1} := by
    ext i; fin_cases i <;> simp [mem_transientSet_iff]
  have hmult : (1 : ℝ) =
      cutoffWorkMultiplier a b 1 3 (1 / 2) (3 / 2) (Equiv.refl (Fin 3)) 1 1 := by
    rw [cutoffWorkMultiplier_apply, htr, Finset.sum_singleton]
    simp only [a, b, Matrix.cons_val_one, Matrix.cons_val_zero, Real.rpow_one, mul_one,
      Real.one_rpow]; norm_num
  have hpw : piecewiseWorkSchedule a b 1 (1 / 2) (3 / 2) (Equiv.refl (Fin 3)) 1 1 1 =
      ![1 / 2, 1, 3 / 2] := by
    ext i; rw [piecewiseWorkSchedule_apply]; fin_cases i <;> simp [a, b]
  exact ⟨a, b, 1, 3, 1 / 2, 3 / 2, Equiv.refl (Fin 3), 1, 1, 1, ha, hb, zero_lt_one,
    by norm_num, by norm_num, by norm_num, hρ, zero_lt_one, zero_lt_one, by omega, zero_lt_one,
    hmult, hpw.symm ▸ hfeas, hpw.symm ▸ hopt⟩

end Papers.arxiv_2309_07787
