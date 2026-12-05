module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.IntervalBounds

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Bounded

/-!
# General Hegselmann--Krause Model: Interval Preliminaries

Preliminary trajectory bounds, uniform repaired trajectory and influence lower bounds, and
diameter contraction and amplification estimates for the attractive--repulsive Hegselmann--Krause
opinion-formation model with a general positive bounded continuous influence kernel
$\psi : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$.

## Main declarations

* **Switching-weight integral & alignment bridges**:
  `intervalIntegrable_switchingWeight`, `integral_switchingWeight_subinterval`,
  `continuousOn_integral_switchingWeight`, `hasDerivAt_integral_switchingWeight`,
  `hk_isPosAlignmentOn_good`, `hk_isNegAlignmentOn_bad`.
* **Directional projection, cross-time distance, and diameter monotonicity bounds**:
  `hk_good_inner_bounds`, `hk_good_norm_sub_le_diam`, `hk_good_diam_le_of_mem_Icc`,
  `hk_good_diam_le`, `hk_bad_inner_bounds`, `hk_bad_norm_sub_le_diam`,
  `hk_bad_diam_le_of_mem_Icc`, `hk_bad_diam_ge`, `hk_good_norm_le_stepMaxNorm`.
* **Uniform trajectory and influence lower bounds (repaired with $2K$)**:
  `hk_cycle_norm_le_repaired`, `hk_uniform_norm_bound_repaired`, `hk_psi_lower_bound_repaired`,
  `hk_psi_lower_bound_repaired_of_summable_log`.
* **Good-interval contraction and bad-interval growth**:
  `bad_sub_lt_good_sub_of_gt_log`, `hk_good_inner_sub_decay`, `hk_good_diam_contraction`,
  `hk_exists_good_contraction_const`, `hk_bad_diam_growth`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`), Sections 2--3
  (`lines 147--578`):
  - Remark 2.3 (`\label{boundpsi}`, `line 149`): `bad_sub_lt_good_sub_of_gt_log`.
  - Lemma 3.1 (`\label{L1}`, `\eqref{scalpr}`): `hk_good_inner_bounds`.
  - Lemma 3.2 (`\label{L2}`, `\eqref{dist}`): `hk_good_norm_sub_le_diam`.
  - Remark 3.3 (`\eqref{dec}`): `hk_good_diam_le_of_mem_Icc`, `hk_good_diam_le`.
  - Lemma 3.4 (`\label{L1-1}`, `\eqref{scalpr-1}`): `hk_bad_inner_bounds`.
  - Lemma 3.5 (`\label{L2-1}`, `\eqref{dist-1}`): `hk_bad_norm_sub_le_diam`.
  - Remark 3.6 (`\eqref{cre}`): `hk_bad_diam_le_of_mem_Icc`, `hk_bad_diam_ge`.
  - Lemma 3.7 (`\label{L3}`, `\eqref{boundsol}`): `hk_good_norm_le_stepMaxNorm`.
  - Proposition 3.8 (`\label{14nov}`, `\eqref{unifboundsol}`, `\eqref{min}`) and Remark 3.9
    (`lines 327--329`): `hk_cycle_norm_le_repaired`, `hk_uniform_norm_bound_repaired`,
    `hk_psi_lower_bound_repaired`, `hk_psi_lower_bound_repaired_of_summable_log`.
  - Proposition 3.10 (`\label{L4}`, `\eqref{4}`): `hk_good_inner_sub_decay`.
  - Proposition 3.11 (`\label{L5}`, `\eqref{n-2}`): `hk_good_diam_contraction`,
    `hk_exists_good_contraction_const`.
  - Lemma 3.12: `hk_bad_diam_growth`.

## Formalization Notes

* **Proposition 3.8 (`\label{14nov}`, lines 320--375 of `main.tex`, `arXiv:2311.13238v1`)**:
  Line 359 drops the term $m_{t_{2n+2}}(1 - e^{K(t_{2n+2} - t_{2n+1})})$ as nonpositive, which holds
  only when $m_{t_{2n+2}} \ge 0$. Replacing $K$ by $2K$ in $M^0$ restores both the uniform norm
  bound (`hk_uniform_norm_bound_repaired`) and the influence lower bound
  (`hk_psi_lower_bound_repaired`) unconditionally while leaving the consensus condition
  `\eqref{sum2}` equivalent via `tendsto_sum_log_hkContractionFactor_iff` (see
  `Papers.arxiv_2311_13238.GeneralHKCounterexamples` for the explicit two-agent counterexample).
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

/-! ### 1. Switching-Weight Integrals and Alignment Bridges -/

private lemma switchingWeight_eq_pow_of_mem_Ioo {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {u : ℝ} (hu : u ∈ Set.Ioo (t n) (t (n + 1))) :
    switchingWeight t u = (-1 : ℝ) ^ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow]
    exact switchingWeight_of_mem_good ht hu
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    exact switchingWeight_of_mem_bad ⟨hu.1.le, hu.2.le⟩

private lemma switchingWeight_ae_eq_pow_uIoc {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → switchingWeight t u = (-1 : ℝ) ^ n := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b := by simp [ae_iff]
  filter_upwards [hne] with u hub hu
  rw [Set.uIoc_of_le hab] at hu
  exact switchingWeight_eq_pow_of_mem_Ioo ht ⟨ha.trans_lt hu.1, (hu.2.lt_of_ne hub).trans_le hb⟩

/-- On any subinterval `[a, b]` contained in `[t n, t (n + 1)]`, the integral of `switchingWeight t`
equals `(-1) ^ n * (b - a)`. -/
theorem integral_switchingWeight_subinterval {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    ∫ u in a..b, switchingWeight t u = (-1 : ℝ) ^ n * (b - a) := by
  rw [intervalIntegral.integral_congr_ae (switchingWeight_ae_eq_pow_uIoc ht ha hab hb),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma intervalIntegrable_switchingWeight_sub {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    IntervalIntegrable (switchingWeight t) volume a b := by
  refine (intervalIntegrable_const (c := (-1 : ℝ) ^ n)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [switchingWeight_ae_eq_pow_uIoc ht ha hab hb] with u hu hmem
  exact (hu hmem).symm

private lemma intervalIntegrable_switchingWeight_zero_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    ∀ n : ℕ, IntervalIntegrable (switchingWeight t) volume 0 (t n)
  | 0 => by simp [ht.zero]
  | n + 1 =>
    (intervalIntegrable_switchingWeight_zero_step ht n).trans
      (intervalIntegrable_switchingWeight_sub ht le_rfl
        (ht.strictMono (Nat.lt_succ_self n)).le le_rfl)

/-- The switching weight `switchingWeight t` of an admissible switching sequence is interval
integrable between any two nonnegative endpoints. -/
theorem intervalIntegrable_switchingWeight {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (switchingWeight t) volume a b := by
  have hzero : ∀ r ≥ 0, IntervalIntegrable (switchingWeight t) volume 0 r := by
    intro r hr
    obtain ⟨n, htn, hr_lt⟩ := ht.exists_mem_Ico_step hr
    exact (intervalIntegrable_switchingWeight_zero_step ht n).trans
      (intervalIntegrable_switchingWeight_sub ht le_rfl htn hr_lt.le)
  exact (hzero a ha).symm.trans (hzero b hb)

/-- Cumulative integral of `switchingWeight t` from any nonnegative base point `a` is continuous on
`[0, ∞)`. -/
theorem continuousOn_integral_switchingWeight {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun r ↦ ∫ u in a..r, switchingWeight t u) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  refine ⟨ε, hε, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsub : (∫ u in a..s, switchingWeight t u) - ∫ u in a..r, switchingWeight t u =
      ∫ u in r..s, switchingWeight t u := by
    have h1 := intervalIntegrable_switchingWeight ht ha hr
    have h2 := intervalIntegrable_switchingWeight ht hr hs
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [hsub, ← Real.norm_eq_abs]
  have hle : ‖∫ u in r..s, switchingWeight t u‖ ≤ 1 * |s - r| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_switchingWeight]
  linarith

/-- On every open switching interval `(t n, t (n + 1))`, the cumulative integral
`r ↦ ∫ u in a..r, switchingWeight t u` (with `0 ≤ a`) has derivative `switchingWeight t s`. -/
theorem hasDerivAt_integral_switchingWeight {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {a : ℝ} (ha : 0 ≤ a) {n : ℕ} {s : ℝ} (hs : s ∈ Set.Ioo (t n) (t (n + 1))) :
    HasDerivAt (fun r ↦ ∫ u in a..r, switchingWeight t u) (switchingWeight t s) s := by
  let C : ℝ := ∫ u in a..(t n), switchingWeight t u
  have haff : HasDerivAt (fun r ↦ C + (-1 : ℝ) ^ n * (r - t n)) (switchingWeight t s) s := by
    rw [switchingWeight_eq_pow_of_mem_Ioo ht hs]
    simpa using (((hasDerivAt_id s).sub_const (t n)).const_mul ((-1 : ℝ) ^ n)).const_add C
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  have h1 := intervalIntegrable_switchingWeight ht ha (ht.nonneg n)
  have h2 := intervalIntegrable_switchingWeight_sub ht le_rfl hr.1.le hr.2.le
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_switchingWeight_subinterval ht le_rfl hr.1.le hr.2.le]

/-- Every solution of the attractive--repulsive Hegselmann--Krause system satisfies positive
pairwise alignment on each attractive interval `[t (2 * n), t (2 * n + 1)]`. -/
theorem hk_isPosAlignmentOn_good {N d : ℕ} {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) (n : ℕ) :
    IsPosAlignmentOn (fun i j s ↦ ψ (x i s, x j s)) x (t (2 * n)) (t (2 * n + 1)) := by
  rw [isPosAlignmentOn_iff]
  refine ⟨fun i ↦ ((isHKSolution_iff.mp hsol i).1).mono fun s hs ↦
      (ht.nonneg (2 * n)).trans hs.1, fun i s hs ↦ ?_⟩
  convert (isHKSolution_iff.mp hsol i).2.2 (2 * n) s hs using 1
  rw [hkRHS_apply, switchingWeight_of_mem_good ht hs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hkRate_apply, one_mul]

/-- Every solution of the attractive--repulsive Hegselmann--Krause system satisfies negative
pairwise alignment on each repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`. -/
theorem hk_isNegAlignmentOn_bad {N d : ℕ} {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) (n : ℕ) :
    IsNegAlignmentOn (fun i j s ↦ ψ (x i s, x j s)) x (t (2 * n + 1)) (t (2 * n + 2)) := by
  rw [isNegAlignmentOn_iff]
  refine ⟨fun i ↦ ((isHKSolution_iff.mp hsol i).1).mono fun s hs ↦
      (ht.nonneg (2 * n + 1)).trans hs.1, fun i s hs ↦ ?_⟩
  convert (isHKSolution_iff.mp hsol i).2.2 (2 * n + 1) s hs using 1
  rw [hkRHS_apply, switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hkRate_apply]
  congr 1
  ring

private lemma hk_weight_bounds {N d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)) {a b : ℝ} :
    ∀ i j : Fin N, ∀ u ∈ Set.Ioo a b,
      0 ≤ ψ (x i u, x j u) ∧ ψ (x i u, x j u) ≤ influenceSupNorm ψ :=
  fun i j u _ ↦ ⟨(hpos (x i u, x j u)).le, le_influenceSupNorm hbdd (x i u, x j u)⟩

/-! ### 2. Directional Projections, Cross-Time Distances, and Step Max-Norm -/

/-- On each attractive interval `[t (2 * n), t (2 * n + 1)]`, every directional projection
`⟨x i s, v⟩` remains between the minimum and maximum projections at the left endpoint
`t (2 * n)`. -/
theorem hk_good_inner_bounds {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) (i : Fin N) :
    Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ inner ℝ (x j (t (2 * n))) v) ≤ inner ℝ (x i s) v ∧
      inner ℝ (x i s) v ≤
        Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
          (fun j ↦ inner ℝ (x j (t (2 * n))) v) := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  have hK : 0 ≤ influenceSupNorm ψ := influenceSupNorm_nonneg hbdd
  have hy := hk_isPosAlignmentOn_good ht hsol n
  have hw := hk_weight_bounds hpos hbdd x (a := t (2 * n)) (b := t (2 * n + 1))
  exact ⟨posAlignment_inf'_le_inner hN hK hy hw hne v hs i,
    posAlignment_inner_le_sup' hN hK hy hw hne v hs i⟩

/-- For any two times `s₁, s₂` in `[t (2 * n), t (2 * n + 1)]`, the cross-time distance
`‖x i s₁ - x j s₂‖` is bounded above by the ensemble diameter at `t (2 * n)`. -/
theorem hk_good_norm_sub_le_diam {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (n : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (t (2 * n)) (t (2 * n + 1)))
    (hs₂ : s₂ ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) (i j : Fin N) :
    ‖x i s₁ - x j s₂‖ ≤ ensembleDiam x (t (2 * n)) := by
  simpa using posAlignment_norm_sub_le hN (influenceSupNorm_nonneg hbdd)
    (hk_isPosAlignmentOn_good ht hsol n) (hk_weight_bounds hpos hbdd x) hs₁ hs₂ i j

/-- At every time `s` in `[t (2 * n), t (2 * n + 1)]`, the ensemble diameter does not exceed its
value at `t (2 * n)`. -/
theorem hk_good_diam_le_of_mem_Icc {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) :
    ensembleDiam x s ≤ ensembleDiam x (t (2 * n)) := by
  simpa using posAlignment_diam_le hN (influenceSupNorm_nonneg hbdd)
    (hk_isPosAlignmentOn_good ht hsol n) (hk_weight_bounds hpos hbdd x) hs

/-- Across each attractive interval `[t (2 * n), t (2 * n + 1)]`, the ensemble diameter is
nonincreasing: `ensembleDiam x (t (2 * n + 1)) ≤ ensembleDiam x (t (2 * n))`. -/
theorem hk_good_diam_le {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) (n : ℕ) :
    ensembleDiam x (t (2 * n + 1)) ≤ ensembleDiam x (t (2 * n)) :=
  hk_good_diam_le_of_mem_Icc hN hpos hbdd ht hsol n
    ⟨(ht.strictMono (by omega : 2 * n < 2 * n + 1)).le, le_rfl⟩

/-- On each repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`, every directional projection
`⟨x i s, v⟩` remains between the minimum and maximum projections at the right endpoint
`t (2 * n + 2)`. -/
theorem hk_bad_inner_bounds {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (v : EuclideanSpace ℝ (Fin d)) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) (i : Fin N) :
    Finset.univ.inf' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
        (fun j ↦ inner ℝ (x j (t (2 * n + 2))) v) ≤ inner ℝ (x i s) v ∧
      inner ℝ (x i s) v ≤
        Finset.univ.sup' ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
          (fun j ↦ inner ℝ (x j (t (2 * n + 2))) v) := by
  let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN⟩, Finset.mem_univ _⟩
  have hK : 0 ≤ influenceSupNorm ψ := influenceSupNorm_nonneg hbdd
  have hy := hk_isNegAlignmentOn_bad ht hsol n
  have hw := hk_weight_bounds hpos hbdd x (a := t (2 * n + 1)) (b := t (2 * n + 2))
  exact ⟨negAlignment_inf'_le_inner hN hK hy hw hne v hs i,
    negAlignment_inner_le_sup' hN hK hy hw hne v hs i⟩

/-- For any two times `s₁, s₂` in `[t (2 * n + 1), t (2 * n + 2)]`, the cross-time distance
`‖x i s₁ - x j s₂‖` is bounded above by the ensemble diameter at `t (2 * n + 2)`. -/
theorem hk_bad_norm_sub_le_diam {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (n : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2)))
    (hs₂ : s₂ ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) (i j : Fin N) :
    ‖x i s₁ - x j s₂‖ ≤ ensembleDiam x (t (2 * n + 2)) := by
  simpa using negAlignment_norm_sub_le hN (influenceSupNorm_nonneg hbdd)
    (hk_isNegAlignmentOn_bad ht hsol n) (hk_weight_bounds hpos hbdd x) hs₁ hs₂ i j

/-- At every time `s` in `[t (2 * n + 1), t (2 * n + 2)]`, the ensemble diameter is bounded above by
its terminal value at `t (2 * n + 2)`. -/
theorem hk_bad_diam_le_of_mem_Icc {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t (2 * n + 1)) (t (2 * n + 2))) :
    ensembleDiam x s ≤ ensembleDiam x (t (2 * n + 2)) := by
  simpa using negAlignment_diam_le hN (influenceSupNorm_nonneg hbdd)
    (hk_isNegAlignmentOn_bad ht hsol n) (hk_weight_bounds hpos hbdd x) hs

/-- Across each repulsive interval `[t (2 * n + 1), t (2 * n + 2)]`, the ensemble diameter at the
left endpoint does not exceed that at the right endpoint:
`ensembleDiam x (t (2 * n + 1)) ≤ ensembleDiam x (t (2 * n + 2))`. -/
theorem hk_bad_diam_ge {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) (n : ℕ) :
    ensembleDiam x (t (2 * n + 1)) ≤ ensembleDiam x (t (2 * n + 2)) :=
  hk_bad_diam_le_of_mem_Icc hN hpos hbdd ht hsol n
    ⟨le_rfl, (ht.strictMono (by omega : 2 * n + 1 < 2 * n + 2)).le⟩

/-- On each attractive interval `[t (2 * n), t (2 * n + 1)]`, every agent's Euclidean norm is
bounded above by `hkStepMaxNorm x t (2 * n)`. -/
theorem hk_good_norm_le_stepMaxNorm {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 1))) (i : Fin N) :
    ‖x i s‖ ≤ hkStepMaxNorm x t (2 * n) := by
  simpa using posAlignment_norm_le hN (influenceSupNorm_nonneg hbdd)
    (hk_isPosAlignmentOn_good ht hsol n) (hk_weight_bounds hpos hbdd x) hs i

/-! ### 3. Repaired Uniform Norm and Influence Lower Bounds -/

/-- Across a full two-step cycle `[t (2 * n), t (2 * n + 2)]`, each agent's Euclidean norm satisfies
`‖x i s‖ ≤ exp (2 * influenceSupNorm ψ * (t (2 * n + 2) - t (2 * n + 1))) *`
`hkStepMaxNorm x t (2 * n)`. -/
theorem hk_cycle_norm_le_repaired {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (t (2 * n)) (t (2 * n + 2))) (i : Fin N) :
    ‖x i s‖ ≤ Real.exp (2 * influenceSupNorm ψ * (t (2 * n + 2) - t (2 * n + 1))) *
      hkStepMaxNorm x t (2 * n) := by
  set K := influenceSupNorm ψ
  have hK : 0 ≤ K := influenceSupNorm_nonneg hbdd
  have hexp_ge : 1 ≤ Real.exp (2 * K * (t (2 * n + 2) - t (2 * n + 1))) :=
    Real.one_le_exp (mul_nonneg (by positivity) (ht.bad_pos n).le)
  rcases le_total s (t (2 * n + 1)) with hs1 | hs1
  · calc ‖x i s‖
      _ ≤ hkStepMaxNorm x t (2 * n) :=
        hk_good_norm_le_stepMaxNorm hN hpos hbdd ht hsol n ⟨hs.1, hs1⟩ i
      _ = 1 * hkStepMaxNorm x t (2 * n) := (one_mul _).symm
      _ ≤ Real.exp (2 * K * (t (2 * n + 2) - t (2 * n + 1))) * hkStepMaxNorm x t (2 * n) :=
        mul_le_mul_of_nonneg_right hexp_ge (by simp)
  · have hbad_le := negAlignment_norm_le_exp_two hN hK (hk_isNegAlignmentOn_bad ht hsol n)
      (hk_weight_bounds hpos hbdd x) ⟨hs1, hs.2⟩ i
    rw [configMaxNorm_apply_eq] at hbad_le
    have hmid : ensembleMaxNorm x (t (2 * n + 1)) ≤ hkStepMaxNorm x t (2 * n) :=
      (ensembleMaxNorm_le_iff (by simp)).mpr fun k ↦
        hk_good_norm_le_stepMaxNorm hN hpos hbdd ht hsol n
          ⟨(ht.strictMono (by omega : 2 * n < 2 * n + 1)).le, le_rfl⟩ k
    exact hbad_le.trans (mul_le_mul_of_nonneg_left hmid (Real.exp_nonneg _))

private lemma hk_stepMaxNorm_even_le {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) :
    ∀ n : ℕ, hkStepMaxNorm x t (2 * n) ≤
      Real.exp ((2 * influenceSupNorm ψ) *
        ∑ p ∈ Finset.range n, (t (2 * p + 2) - t (2 * p + 1))) * configMaxNorm x₀
  | 0 => by
    have hx0 : (fun i ↦ x i (t 0)) = x₀ := by
      ext i
      rw [ht.zero, (isHKSolution_iff.mp hsol i).2.1]
    simp [← configMaxNorm_apply_eq, hx0]
  | n + 1 => by
    have ih := hk_stepMaxNorm_even_le hN hpos hbdd ht hsol n
    have hstep : hkStepMaxNorm x t (2 * (n + 1)) ≤
        Real.exp (2 * influenceSupNorm ψ * (t (2 * n + 2) - t (2 * n + 1))) *
          hkStepMaxNorm x t (2 * n) := by
      rw [hkStepMaxNorm_apply, ensembleMaxNorm_le_iff
        (mul_nonneg (Real.exp_nonneg _) (by simp))]
      intro i
      exact hk_cycle_norm_le_repaired hN hpos hbdd ht hsol n
        ⟨(ht.strictMono (by omega : 2 * n < 2 * n + 2)).le, le_rfl⟩ i
    calc hkStepMaxNorm x t (2 * (n + 1))
      _ ≤ Real.exp (2 * influenceSupNorm ψ * (t (2 * n + 2) - t (2 * n + 1))) *
            (Real.exp ((2 * influenceSupNorm ψ) *
              ∑ p ∈ Finset.range n, (t (2 * p + 2) - t (2 * p + 1))) * configMaxNorm x₀) :=
        hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))
      _ = Real.exp ((2 * influenceSupNorm ψ) *
            ∑ p ∈ Finset.range (n + 1), (t (2 * p + 2) - t (2 * p + 1))) * configMaxNorm x₀ := by
        rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add, add_comm]

/-- Repaired uniform trajectory bound: when the repulsive interval lengths `t (2 * p + 2) -
t (2 * p + 1)` are summable, `ensembleMaxNorm x s ≤ hkRadiusBound (2 * influenceSupNorm ψ) t x₀`
for all `s ≥ 0`. -/
theorem hk_uniform_norm_bound_repaired {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    {s : ℝ} (hs : 0 ≤ s) :
    ensembleMaxNorm x s ≤ hkRadiusBound (2 * influenceSupNorm ψ) t x₀ := by
  set K := influenceSupNorm ψ
  have hK : 0 ≤ K := influenceSupNorm_nonneg hbdd
  obtain ⟨n, hsn⟩ := ht.exists_mem_Ico_even hs
  rw [ensembleMaxNorm_le_iff (hkRadiusBound_nonneg (2 * K) t x₀)]
  intro i
  have h1 := hk_cycle_norm_le_repaired hN hpos hbdd ht hsol n ⟨hsn.1, hsn.2.le⟩ i
  have h2 := hk_stepMaxNorm_even_le hN hpos hbdd ht hsol n
  have hsum_le : ∑ p ∈ Finset.range (n + 1), (t (2 * p + 2) - t (2 * p + 1)) ≤
      ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1)) :=
    hbad.sum_le_tsum (Finset.range (n + 1)) fun p _ ↦ (ht.bad_pos p).le
  calc ‖x i s‖
    _ ≤ Real.exp (2 * K * (t (2 * n + 2) - t (2 * n + 1))) *
          (Real.exp ((2 * K) * ∑ p ∈ Finset.range n, (t (2 * p + 2) - t (2 * p + 1))) *
            configMaxNorm x₀) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
    _ = Real.exp ((2 * K) * ∑ p ∈ Finset.range (n + 1), (t (2 * p + 2) - t (2 * p + 1))) *
          configMaxNorm x₀ := by
      rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add, add_comm]
    _ ≤ Real.exp ((2 * K) * ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) * configMaxNorm x₀ :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
        (configMaxNorm_nonneg x₀)
    _ = hkRadiusBound (2 * K) t x₀ := by rw [hkRadiusBound_def, configMaxNorm_def]

/-- Repaired uniform influence lower bound: for positive bounded continuous `ψ` and summable
repulsive interval lengths, `hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀)` bounds
`ψ (x i s, x j s)` below for all `s ≥ 0` and `i, j : Fin N`. -/
theorem hk_psi_lower_bound_repaired {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin N) :
    hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀) ≤ ψ (x i s, x j s) := by
  have hM := hk_uniform_norm_bound_repaired hN hpos hbdd ht hbad hsol hs
  exact hkPsiMin_le hcont ((norm_le_ensembleMaxNorm x i s).trans hM)
    ((norm_le_ensembleMaxNorm x j s).trans hM)

/-- Corollary of `hk_psi_lower_bound_repaired` under summability of
`Real.log (badGrowthFactor (influenceSupNorm ψ) t p)` and the short repulsive interval bound
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ`. -/
theorem hk_psi_lower_bound_repaired_of_summable_log {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    {s : ℝ} (hs : 0 ≤ s) (i j : Fin N) :
    hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀) ≤ ψ (x i s, x j s) :=
  hk_psi_lower_bound_repaired hN hpos hbdd hcont ht
    (summable_bad_of_summable_log_badGrowthFactor (influenceSupNorm_pos hpos hbdd) ht htn hsum1)
    hsol hs i j

/-! ### 4. Good-Interval Contraction and Bad-Interval Amplification -/

/-- For any unit vector `v` and intermediate times `t (2 * n) ≤ s₁ ≤ s₂ ≤ t (2 * n + 1)` in an
attractive interval, the projected difference `⟨x i s₂ - x j s₂, v⟩` decays toward the initial
interval diameter `ensembleDiam x (t (2 * n))`. -/
theorem hk_good_inner_sub_decay {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (n : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : t (2 * n) ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t (2 * n + 1)) (i j : Fin N) :
    inner ℝ (x i s₂ - x j s₂) v ≤
      Real.exp (-influenceSupNorm ψ * (s₂ - s₁)) * inner ℝ (x i s₁ - x j s₁) v +
        (1 - Real.exp (-influenceSupNorm ψ * (s₂ - s₁))) * ensembleDiam x (t (2 * n)) := by
  simpa using posAlignment_inner_sub_le hN (influenceSupNorm_nonneg hbdd)
    (hk_isPosAlignmentOn_good ht hsol n) (hk_weight_bounds hpos hbdd x) hv hs₁ hs₁₂ hs₂ i j

/-- Explicit good-interval diameter contraction: for summable repulsive interval lengths, the
contraction factor `hkContractionFactor K ψ_rep t n` (with
`ψ_rep = hkPsiMin ψ (hkRadiusBound (2 * K) t x₀)`) lies strictly in `(0, 1)` and bounds
`ensembleDiam x (t (2 * n + 1))` in terms of `ensembleDiam x (t (2 * n))`. -/
theorem hk_good_diam_contraction {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) (n : ℕ) :
    hkContractionFactor (influenceSupNorm ψ)
        (hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀)) t n ∈ Set.Ioo (0 : ℝ) 1 ∧
      ensembleDiam x (t (2 * n + 1)) ≤
        hkContractionFactor (influenceSupNorm ψ)
          (hkPsiMin ψ (hkRadiusBound (2 * influenceSupNorm ψ) t x₀)) t n *
          ensembleDiam x (t (2 * n)) := by
  set K := influenceSupNorm ψ
  set ψ_rep := hkPsiMin ψ (hkRadiusBound (2 * K) t x₀)
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hM : 0 ≤ hkRadiusBound (2 * K) t x₀ := hkRadiusBound_nonneg (2 * K) t x₀
  have hψ_pos : 0 < ψ_rep := hkPsiMin_pos hM hpos hcont
  have hψ_le : ψ_rep ≤ K := hkPsiMin_le_influenceSupNorm hM hpos hbdd hcont
  refine ⟨⟨hkContractionFactor_pos hψ_pos hψ_le (ht.good_pos n),
      hkContractionFactor_lt_one hψ_pos hψ_le (ht.good_pos n)⟩, ?_⟩
  have h := posAlignment_diam_contraction_const hN
    (ht.strictMono (by omega : 2 * n < 2 * n + 1)).le hK hψ_pos.le
    (hk_isPosAlignmentOn_good ht hsol n) fun i j s hs ↦
      ⟨hk_psi_lower_bound_repaired hN hpos hbdd hcont ht hbad hsol
        ((ht.nonneg (2 * n)).trans hs.1.le) i j, le_influenceSupNorm hbdd _⟩
  simpa [hkContractionFactor_def] using h

/-- Uniform-in-`N` good-interval diameter contraction: for any initial radius bound `R ≥ 0` and
step index `n`, there exists `C ∈ (0, 1)` independent of the agent count `N` such that every
solution starting inside `configMaxNorm x₀ ≤ R` contracts by at most `C` across
`[t (2 * n), t (2 * n + 1)]`. -/
theorem hk_exists_good_contraction_const {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (hbad : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1))
    {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    ∃ C ∈ Set.Ioo (0 : ℝ) 1, ∀ (N : ℕ), 2 ≤ N →
      ∀ (x₀ : Fin N → EuclideanSpace ℝ (Fin d)), configMaxNorm x₀ ≤ R →
      ∀ (x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)), IsHKSolution t ψ x₀ x →
        ensembleDiam x (t (2 * n + 1)) ≤ C * ensembleDiam x (t (2 * n)) := by
  let K := influenceSupNorm ψ
  let M_R := Real.exp ((2 * K) * ∑' p : ℕ, (t (2 * p + 2) - t (2 * p + 1))) * R
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  have hMR : 0 ≤ M_R := mul_nonneg (Real.exp_nonneg _) hR
  let ψ_R := hkPsiMin ψ M_R
  have hψ_pos : 0 < ψ_R := hkPsiMin_pos hMR hpos hcont
  have hψ_le : ψ_R ≤ K := hkPsiMin_le_influenceSupNorm hMR hpos hbdd hcont
  refine ⟨hkContractionFactor K ψ_R t n,
    ⟨hkContractionFactor_pos hψ_pos hψ_le (ht.good_pos n),
      hkContractionFactor_lt_one hψ_pos hψ_le (ht.good_pos n)⟩,
    fun N hN x₀ hx₀ x hsol ↦ ?_⟩
  have hrad_le : hkRadiusBound (2 * K) t x₀ ≤ M_R := by
    rw [hkRadiusBound_def, ← configMaxNorm_def]
    exact mul_le_mul_of_nonneg_left hx₀ (Real.exp_nonneg _)
  have h := posAlignment_diam_contraction_const hN
    (ht.strictMono (by omega : 2 * n < 2 * n + 1)).le hK hψ_pos.le
    (hk_isPosAlignmentOn_good ht hsol n) fun i j s hs ↦ by
      have hM := (hk_uniform_norm_bound_repaired hN hpos hbdd ht hbad hsol
        ((ht.nonneg (2 * n)).trans hs.1.le)).trans hrad_le
      exact ⟨hkPsiMin_le hcont ((norm_le_ensembleMaxNorm x i s).trans hM)
        ((norm_le_ensembleMaxNorm x j s).trans hM), le_influenceSupNorm hbdd _⟩
  simpa [hkContractionFactor_def] using h

/-- Across each repulsive interval `[t (2 * n + 1), t (2 * n + 2)]` satisfying
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ`, the ensemble diameter grows by
at most `badGrowthFactor (influenceSupNorm ψ) t n`. -/
theorem hk_bad_diam_growth {N d : ℕ} (hN : 2 ≤ N)
    {ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : ∀ p, 0 < ψ p) (hbdd : Bornology.IsBounded (Set.range ψ))
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hsol : IsHKSolution t ψ x₀ x) (n : ℕ) :
    ensembleDiam x (t (2 * n + 2)) ≤
      badGrowthFactor (influenceSupNorm ψ) t n * ensembleDiam x (t (2 * n + 1)) := by
  have h := negAlignment_diam_growth hN
    (ht.strictMono (by omega : 2 * n + 1 < 2 * n + 2)).le
    (influenceSupNorm_pos hpos hbdd) (htn n)
    (hk_isNegAlignmentOn_bad ht hsol n) (hk_weight_bounds hpos hbdd x)
  simpa [badGrowthFactor_def] using h

/-- When every repulsive interval satisfies `t (2 * p + 2) - t (2 * p + 1) < Real.log 2 / K` and
every attractive interval satisfies `Real.log (1 + K / ψ₀) / K < t (2 * q + 1) - t (2 * q)` for
`0 < ψ₀ ≤ K`, every repulsive interval is strictly shorter than every attractive interval. -/
theorem bad_sub_lt_good_sub_of_gt_log {K ψ₀ : ℝ} (hψ₀ : 0 < ψ₀) (hψK : ψ₀ ≤ K)
    {t : ℕ → ℝ} (htn : ∀ p : ℕ, t (2 * p + 2) - t (2 * p + 1) < Real.log 2 / K)
    (hgt : ∀ q : ℕ, Real.log (1 + K / ψ₀) / K < t (2 * q + 1) - t (2 * q)) (p q : ℕ) :
    t (2 * p + 2) - t (2 * p + 1) < t (2 * q + 1) - t (2 * q) := by
  have hK : 0 < K := hψ₀.trans_le hψK
  have hle : Real.log 2 / K ≤ Real.log (1 + K / ψ₀) / K :=
    div_le_div_of_nonneg_right (log_two_le_log_one_add_div hψ₀ hψK) hK.le
  exact ((htn p).trans_le hle).trans (hgt q)

end Papers.arxiv_2311_13238
