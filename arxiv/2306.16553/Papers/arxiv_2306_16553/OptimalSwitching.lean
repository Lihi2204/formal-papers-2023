module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_16553.PeriodicFluctuations

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Optimal Switching Cycle and Snowball vs. Social Inertia Effects

This module formalizes Example 4.4 (optimal cycle of switching under periodic influencer
fluctuations) and the analytical comparative statics of Subsection 5.2 (snowball effect and social
inertia) of `arXiv:2306.16553v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».sum_abs_diff_periodicMkvSeq_two_mul_period`: telescoping identity for
  cumulative opinion changes over `m` full `2T`-cycles.
* `Papers.«arxiv-2306.16553».switchingAsymptoticGain`,
  `Papers.«arxiv-2306.16553».tendsto_cesaro_switching_gain`: asymptotic average switching gain
  $V(T)$ and exact Cesàro convergence.
* `Papers.«arxiv-2306.16553».switchingGainCont`,
  `Papers.«arxiv-2306.16553».hasDerivAt_switchingGainCont`,
  `Papers.«arxiv-2306.16553».sinh_ineq_of_nonneg`,
  `Papers.«arxiv-2306.16553».strictAntiOn_switchingGainCont`,
  `Papers.«arxiv-2306.16553».switchingAsymptoticGain_unique_max_one`: real-analytic derivative,
  $\sinh$ sign reduction, strict decrease in $T$, and unique optimality of $T = 1$.
* `Papers.«arxiv-2306.16553».switchingAsymptoticGain_erratum`: concrete counterexample witnessing
  the omitted gain factor $Q$ in the closed-form expressions for $V(T)$ and $V(1)$ when $Q = 2$.
* `Papers.«arxiv-2306.16553».strictMonoOn_periodicLimSup_peer`,
  `Papers.«arxiv-2306.16553».strictMonoOn_periodicMaxSeq_peer`: snowball effect on asymptotic and
  finite-time oscillation peaks as peer influence $c$ increases.
* `Papers.«arxiv-2306.16553».halfCycleActiveTransitionRatio`,
  `Papers.«arxiv-2306.16553».halfCycleInactiveTransitionRatio`,
  `Papers.«arxiv-2306.16553».strictAntiOn_halfCycleTransitionRatio`,
  `Papers.«arxiv-2306.16553».strictMonoOn_periodicLimSup_relGap`,
  `Papers.«arxiv-2306.16553».strictMonoOn_periodicLimInf_relGap`: social inertia on within-cycle
  transition speed and multi-cycle convergence rate.

## Source correspondence

* Subsection 4.2, Example 4.4 (Optimal cycle of switching, lines 1252--1299).
* Subsection 5.2 (`\label{subs:NumX0det}`, lines 1773--1834): snowball effect and social inertia.

## Formalization notes

In Example 4.4 of `arXiv:2306.16553v1`, line 1258 defines the asymptotic average gain with a
proportionality factor $Q \ge 0$,
$V(T) := \lim_{t \to \infty} \frac{1}{t} \sum_{s=1}^t Q |P^{\mathrm{MKV}}(s) -
P^{\mathrm{MKV}}(s-1)|$, whereas lines 1274, 1278, and 1295 omit the factor $Q$ (writing
$V(T) = \frac{1}{T}\frac{1-c^T}{1+c^T}\frac{c^0}{1-c}$ and $V(1) = \frac{c^0}{1+c}$ instead of
$Q \cdot \frac{1}{T}\frac{1-c^T}{1+c^T}\frac{c^0}{1-c}$ and $\frac{Q c^0}{1+c}$). At $Q = 2$,
$c = 1/2$, $c^0 = 1/2$, $T = 1$, the limit equals $2/3 \neq 1/3$ (see
`switchingAsymptoticGain_erratum`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal Topology

/-! ### Example 4.4: Optimal cycle of switching -/

section OptimalSwitching

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ s ∈ Finset.Icc 1 N, f s) = ∑ s ∈ Finset.range N, f (s + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]

/-- Telescoping identity for cumulative opinion changes over `m` full `2T`-cycles:
$\sum_{s=1}^{2mT} |P^{\mathrm{MKV}}(s) - P^{\mathrm{MKV}}(s-1)| =
\sum_{k=0}^{m-1} (P^{\max}_k - P^{\min}_k + P^{\max}_k - P^{\min}_{k+1})$. -/
theorem sum_abs_diff_periodicMkvSeq_two_mul_period {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) (T m : ℕ) :
    (∑ s ∈ Finset.Icc 1 (2 * m * T),
        |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) =
      ∑ k ∈ Finset.range m,
        (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k +
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1))) := by
  rw [sum_Icc_one_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) * T = 2 * m * T + T + T by ring, Finset.sum_range_add,
        Finset.sum_range_add, ih, Finset.sum_range_succ]
      have hup : (∑ u ∈ Finset.range T,
            |periodicMkvSeq c c0 T (2 * m * T + u + 1) - periodicMkvSeq c c0 T (2 * m * T + u)|) =
          periodicMaxSeq c c0 T m - periodicMinSeq c c0 T m := by
        have hcongr (u : ℕ) (hu : u ∈ Finset.range T) :
            |periodicMkvSeq c c0 T (2 * m * T + u + 1) - periodicMkvSeq c c0 T (2 * m * T + u)| =
              periodicMkvSeq c c0 T (2 * m * T + (u + 1)) - periodicMkvSeq c c0 T (2 * m * T + u) :=
          abs_of_nonneg <| sub_nonneg.mpr <|
            periodicMkvSeq_le_succ_active hc0 hc1 hc0_nonneg (T := T) (k := m) (by omega)
              (by have := Finset.mem_range.mp hu; nlinarith)
        rw [Finset.sum_congr rfl hcongr,
          Finset.sum_range_sub (fun u ↦ periodicMkvSeq c c0 T (2 * m * T + u)) T]
        simp [periodicMaxSeq_def, periodicMinSeq_def, Nat.add_mul, one_mul]
      have hdown : (∑ u ∈ Finset.range T,
            |periodicMkvSeq c c0 T (2 * m * T + T + u + 1) -
              periodicMkvSeq c c0 T (2 * m * T + T + u)|) =
          periodicMaxSeq c c0 T m - periodicMinSeq c c0 T (m + 1) := by
        have hcongr (u : ℕ) (hu : u ∈ Finset.range T) :
            |periodicMkvSeq c c0 T (2 * m * T + T + u + 1) -
              periodicMkvSeq c c0 T (2 * m * T + T + u)| =
              periodicMkvSeq c c0 T ((2 * m + 1) * T + u) -
                periodicMkvSeq c c0 T ((2 * m + 1) * T + (u + 1)) := by
          have hlt := Finset.mem_range.mp hu
          have hanti := periodicMkvSeq_succ_le_inactive hc0 hc1 hc0_nonneg (T := T) (k := m)
            (t := (2 * m + 1) * T + u) (by omega) (by nlinarith)
          rw [abs_sub_comm, show 2 * m * T + T + u = (2 * m + 1) * T + u by ring]
          exact abs_of_nonneg (sub_nonneg.mpr hanti)
        rw [Finset.sum_congr rfl hcongr,
          Finset.sum_range_sub' (fun u ↦ periodicMkvSeq c c0 T ((2 * m + 1) * T + u)) T]
        simp [periodicMaxSeq_def, periodicMinSeq_def,
          show 2 * (m + 1) * T = (2 * m + 1) * T + T by ring]
      rw [hup, hdown, add_assoc]

/-- Closed-form asymptotic average switching gain per unit time:
$V(T) = Q \cdot \frac{1}{T} \frac{1 - c^T}{1 + c^T} \frac{c^0}{1 - c}$. -/
def switchingAsymptoticGain (Q c c0 : ℝ) (T : ℕ) : ℝ :=
  Q * (T : ℝ)⁻¹ * ((1 - c ^ T) / (1 + c ^ T)) * (c0 / (1 - c))

lemma switchingAsymptoticGain_def (Q c c0 : ℝ) (T : ℕ) :
    switchingAsymptoticGain Q c c0 T =
      Q * (T : ℝ)⁻¹ * ((1 - c ^ T) / (1 + c ^ T)) * (c0 / (1 - c)) := rfl

/-- Exact Cesàro limit $V(T) = \lim_{t \to \infty} \frac{1}{t} \sum_{s=1}^t Q |P^{\mathrm{MKV}}(s)
- P^{\mathrm{MKV}}(s - 1)|$ for every period $T \ge 1$. -/
theorem tendsto_cesaro_switching_gain (Q : ℝ) {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
        Q * |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|)
      atTop (𝓝 (switchingAsymptoticGain Q c c0 T)) := by
  let B : ℝ := c0 / (1 - c)
  let Δ : ℝ := periodicLimSup c c0 T - periodicLimInf c c0 T
  have hB_nonneg : 0 ≤ B := div_nonneg hc0_nonneg (sub_nonneg.mpr hc1.le)
  have hΔ_nonneg : 0 ≤ Δ := by
    dsimp only [Δ]; rw [periodicLimSup_sub_periodicLimInf]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hc0 hc1.le)) (by positivity))
      hB_nonneg
  have hΔ_le : Δ ≤ B := by
    dsimp only [Δ]; rw [periodicLimSup_sub_periodicLimInf]
    exact mul_le_of_le_one_left hB_nonneg <| (div_le_one (by positivity)).mpr <| by
      linarith [pow_nonneg hc0 T]
  have hsup_nonneg : 0 ≤ periodicLimSup c c0 T := by
    rw [periodicLimSup_def]; positivity
  have hinf_nonneg : 0 ≤ periodicLimInf c c0 T := by
    rw [periodicLimInf_def]; positivity
  have herr_k (k : ℕ) :
      |(periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k) - Δ| ≤ 2 * B * c ^ k := by
    rw [periodicMaxSeq_eq hc0 hc1 c0 T k, periodicMinSeq_eq hc0 hc1 c0 T k]
    have h1 : periodicLimSup c c0 T ≤ B := by
      rw [periodicLimSup_def]; dsimp only [B]
      exact mul_le_of_le_one_left hB_nonneg ((div_le_one (by positivity)).mpr
        (by linarith [pow_nonneg hc0 T]))
    have h2 : periodicLimInf c c0 T ≤ B := by
      rw [periodicLimInf_eq_pow_mul_periodicLimSup]
      exact (mul_le_of_le_one_left hsup_nonneg (pow_le_one₀ hc0 hc1.le)).trans h1
    have hp1 : c ^ ((2 * k + 2) * T) ≤ c ^ k := pow_le_pow_of_le_one hc0 hc1.le (by nlinarith)
    have hp2 : c ^ (2 * k * T) ≤ c ^ k := pow_le_pow_of_le_one hc0 hc1.le (by nlinarith)
    have hrew : (1 - c ^ ((2 * k + 2) * T)) * periodicLimSup c c0 T -
        (1 - c ^ (2 * k * T)) * periodicLimInf c c0 T - Δ =
        c ^ (2 * k * T) * periodicLimInf c c0 T -
          c ^ ((2 * k + 2) * T) * periodicLimSup c c0 T := by dsimp only [Δ]; ring
    rw [hrew]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      nlinarith [pow_nonneg hc0 (2 * k * T), pow_nonneg hc0 ((2 * k + 2) * T),
        pow_nonneg hc0 k]
  let Ctot : ℝ := 4 * B / (1 - c) + B + (2 * T : ℝ) * B + 2 * B
  have hbound (t : ℕ) (ht : 1 ≤ t) :
      |(t : ℝ)⁻¹ * (∑ s ∈ Finset.Icc 1 t,
          |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) -
        (T : ℝ)⁻¹ * Δ| ≤ Ctot * (t : ℝ)⁻¹ := by
    let m := t / (2 * T)
    let r := t % (2 * T)
    have htr : t = 2 * m * T + r := by
      calc
        t = 2 * T * m + r := (Nat.div_add_mod t (2 * T)).symm
        _ = 2 * m * T + r := by ring
    have hr_lt : r < 2 * T := Nat.mod_lt t (by omega : 0 < 2 * T)
    have hsplit : (∑ s ∈ Finset.Icc 1 t,
          |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) =
        (∑ s ∈ Finset.Icc 1 (2 * m * T),
          |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) +
        ∑ u ∈ Finset.range r,
          |periodicMkvSeq c c0 T (2 * m * T + u + 1) - periodicMkvSeq c c0 T (2 * m * T + u)| := by
      conv_lhs => rw [htr]
      rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, Finset.sum_range_add]
      simp only [Nat.add_sub_cancel]
    have hmain : (∑ k ∈ Finset.range m,
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k +
            (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1)))) =
        2 * (∑ k ∈ Finset.range m, (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) -
          periodicMinSeq c c0 T m := by
      have htel := Finset.sum_range_sub (periodicMinSeq c c0 T) m
      rw [periodicMinSeq_zero, sub_zero] at htel
      have hrew : (∑ k ∈ Finset.range m,
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k +
            (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1)))) =
          2 * (∑ k ∈ Finset.range m, (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) -
            ∑ k ∈ Finset.range m, (periodicMinSeq c c0 T (k + 1) - periodicMinSeq c c0 T k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, htel]
    have hsum_err : |2 * (∑ k ∈ Finset.range m,
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) - 2 * (m : ℝ) * Δ| ≤
        4 * B / (1 - c) := by
      have h1 : |(∑ k ∈ Finset.range m, (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) -
          (m : ℝ) * Δ| ≤ 2 * B / (1 - c) := by
        have hsub : (∑ k ∈ Finset.range m, (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) -
            (m : ℝ) * Δ =
            ∑ k ∈ Finset.range m, ((periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k) - Δ) := by
          simp [Finset.sum_sub_distrib]
        rw [hsub]
        calc
          |∑ k ∈ Finset.range m, ((periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k) - Δ)| ≤
              ∑ k ∈ Finset.range m, |(periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k) - Δ| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range m, 2 * B * c ^ k := Finset.sum_le_sum fun k _ ↦ herr_k k
          _ = 2 * B * ∑ k ∈ Finset.range m, c ^ k := by rw [← Finset.mul_sum]
          _ ≤ 2 * B * ((1 - c)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq hc1.ne, ← neg_sub 1 c, ← neg_sub 1 (c ^ m), neg_div_neg_eq, ← one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hc0 m])
              (sub_nonneg.mpr hc1.le)
          _ = 2 * B / (1 - c) := by ring
      have h2 : 2 * ((∑ k ∈ Finset.range m,
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) - (m : ℝ) * Δ) =
          2 * (∑ k ∈ Finset.range m, (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) -
            2 * (m : ℝ) * Δ := by ring
      rw [← h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        2 * |(∑ k ∈ Finset.range m, (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) -
            (m : ℝ) * Δ| ≤ 2 * (2 * B / (1 - c)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 4 * B / (1 - c) := by ring
    have hmin_bd : |periodicMinSeq c c0 T m| ≤ B := by
      rw [periodicMinSeq_def, abs_of_nonneg (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T _).1]
      exact (periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T _).2
    have hrem_bd : |(∑ u ∈ Finset.range r,
        |periodicMkvSeq c c0 T (2 * m * T + u + 1) - periodicMkvSeq c c0 T (2 * m * T + u)|)| ≤
        (2 * T : ℝ) * B := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      calc
        (∑ u ∈ Finset.range r,
            |periodicMkvSeq c c0 T (2 * m * T + u + 1) - periodicMkvSeq c c0 T (2 * m * T + u)|) ≤
            ∑ _ ∈ Finset.range r, B := Finset.sum_le_sum fun u _ ↦ by
          have hb1 := periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T (2 * m * T + u + 1)
          have hb2 := periodicMkvSeq_bounds hc0 hc1 hc0_nonneg T (2 * m * T + u)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ = (r : ℝ) * B := by simp
        _ ≤ (2 * T : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le) hB_nonneg
    have hgrid_diff : |2 * (m : ℝ) * Δ - (t : ℝ) * ((T : ℝ)⁻¹ * Δ)| ≤ 2 * B := by
      have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
      have hcast : (t : ℝ) = 2 * (m : ℝ) * T + r := by exact_mod_cast htr
      have hrew : 2 * (m : ℝ) * Δ - (t : ℝ) * ((T : ℝ)⁻¹ * Δ) =
          -((r : ℝ) * (T : ℝ)⁻¹ * Δ) := by
        rw [hcast]; field_simp [hT_pos.ne']; ring
      rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
      have hrT : (r : ℝ) * (T : ℝ)⁻¹ ≤ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hT_pos]; exact_mod_cast hr_lt.le
      nlinarith
    have hnum_err : |(∑ s ∈ Finset.Icc 1 t,
          |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) -
        (t : ℝ) * ((T : ℝ)⁻¹ * Δ)| ≤ Ctot := by
      rw [hsplit, sum_abs_diff_periodicMkvSeq_two_mul_period hc0 hc1 hc0_nonneg T m, hmain]
      let X1 := 2 * (∑ k ∈ Finset.range m,
        (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) - 2 * (m : ℝ) * Δ
      let X2 := -periodicMinSeq c c0 T m
      let X3 := ∑ u ∈ Finset.range r,
        |periodicMkvSeq c c0 T (2 * m * T + u + 1) - periodicMkvSeq c c0 T (2 * m * T + u)|
      let X4 := 2 * (m : ℝ) * Δ - (t : ℝ) * ((T : ℝ)⁻¹ * Δ)
      have hdecomp : 2 * (∑ k ∈ Finset.range m,
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k)) - periodicMinSeq c c0 T m + X3 -
          (t : ℝ) * ((T : ℝ)⁻¹ * Δ) = (X1 + X2) + (X3 + X4) := by
        dsimp only [X1, X2, X4]; ring
      rw [hdecomp]
      calc
        |(X1 + X2) + (X3 + X4)| ≤ |X1 + X2| + |X3 + X4| := abs_add_le _ _
        _ ≤ (|X1| + |X2|) + (|X3| + |X4|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ Ctot := by
          dsimp only [X1, X2, X3, X4, Ctot]; rw [abs_neg]; linarith
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    have hmul_inv : (t : ℝ)⁻¹ * (∑ s ∈ Finset.Icc 1 t,
          |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) - (T : ℝ)⁻¹ * Δ =
        (t : ℝ)⁻¹ * ((∑ s ∈ Finset.Icc 1 t,
          |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) -
          (t : ℝ) * ((T : ℝ)⁻¹ * Δ)) := by field_simp [ht_pos.ne']
    rw [hmul_inv, abs_mul, abs_of_pos (inv_pos.mpr ht_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right hnum_err (inv_nonneg.mpr ht_pos.le)
  have hbase : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
        |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) atTop (𝓝 ((T : ℝ)⁻¹ * Δ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun t : ℕ ↦ Ctot * (t : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := Ctot)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with t ht
    simpa [Real.norm_eq_abs] using hbound t ht
  have heq : Q * ((T : ℝ)⁻¹ * Δ) = switchingAsymptoticGain Q c c0 T := by
    dsimp only [Δ, switchingAsymptoticGain]; rw [periodicLimSup_sub_periodicLimInf]; ring
  rw [← heq]
  have hQ : (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
      Q * |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) =
      fun t : ℕ ↦ Q * ((t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
        |periodicMkvSeq c c0 T s - periodicMkvSeq c c0 T (s - 1)|) := by
    ext t; rw [← Finset.mul_sum]; ring
  rw [hQ]
  exact tendsto_const_nhds.mul hbase

/-- Cycle-average limit $V(T) = \frac{1}{2T} \lim_{m \to \infty} \frac{1}{m} \sum_{k=0}^{m-1}
Q (P^{\max}_k - P^{\min}_k + P^{\max}_k - P^{\min}_{k+1})$ across full `2T`-cycles. -/
theorem tendsto_cycle_avg_switching_gain (Q : ℝ) {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hc0_nonneg : 0 ≤ c0) {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun m : ℕ ↦ (2 * (T : ℝ))⁻¹ * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
        Q * (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k +
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1)))))
      atTop (𝓝 (switchingAsymptoticGain Q c c0 T)) := by
  have hsub : Tendsto (fun m : ℕ ↦ 2 * m * T) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by nlinarith⟩
  have hcomp := (tendsto_cesaro_switching_gain Q hc0 hc1 hc0_nonneg hT).comp hsub
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  dsimp only [Function.comp_def]
  rw [← Finset.mul_sum, sum_abs_diff_periodicMkvSeq_two_mul_period hc0 hc1 hc0_nonneg T m,
    ← Finset.mul_sum]
  push_cast; ring

/-- Real-analytic extension $V(\tau) = Q \tau^{-1} \frac{1 - c^\tau}{1 + c^\tau} \frac{c^0}{1 - c}$
of `switchingAsymptoticGain` to positive real durations $\tau > 0$. -/
def switchingGainCont (Q c c0 τ : ℝ) : ℝ :=
  Q * τ⁻¹ * ((1 - c ^ τ) / (1 + c ^ τ)) * (c0 / (1 - c))

@[simp] lemma switchingGainCont_natCast (Q c c0 : ℝ) (T : ℕ) :
    switchingGainCont Q c c0 (T : ℝ) = switchingAsymptoticGain Q c c0 T := by
  simp [switchingGainCont, switchingAsymptoticGain]

/-- Derivative formula for `switchingGainCont Q c c0` at $\tau > 0$ when $c > 0$. -/
theorem hasDerivAt_switchingGainCont (Q : ℝ) {c : ℝ} (hc_pos : 0 < c) (c0 : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (switchingGainCont Q c c0)
      ((Q * (c0 / (1 - c))) *
        (-(1 / τ ^ 2) * ((1 - c ^ τ) / (1 + c ^ τ)) +
          (1 / τ) * ((-2 * Real.log c * c ^ τ) / (1 + c ^ τ) ^ 2))) τ := by
  have hcτ_pos : 0 < c ^ τ := Real.rpow_pos_of_pos hc_pos τ
  have hden_ne : 1 + c ^ τ ≠ 0 := by linarith
  have hpow_d : HasDerivAt (fun x : ℝ ↦ c ^ x) (Real.log c * c ^ τ) τ := by
    simpa using (hasDerivAt_id τ).const_rpow hc_pos
  have hnum_d : HasDerivAt (fun x : ℝ ↦ 1 - c ^ x) (-(Real.log c * c ^ τ)) τ :=
    hpow_d.const_sub 1
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + c ^ x) (Real.log c * c ^ τ) τ :=
    hpow_d.const_add 1
  have hquot_d : HasDerivAt (fun x : ℝ ↦ (1 - c ^ x) / (1 + c ^ x))
      ((-2 * Real.log c * c ^ τ) / (1 + c ^ τ) ^ 2) τ := by
    convert hnum_d.div hden_d hden_ne using 1
    field_simp [hden_ne]; ring
  have hprod_d : HasDerivAt (fun x : ℝ ↦ x⁻¹ * ((1 - c ^ x) / (1 + c ^ x)))
      (-(1 / τ ^ 2) * ((1 - c ^ τ) / (1 + c ^ τ)) +
        (1 / τ) * ((-2 * Real.log c * c ^ τ) / (1 + c ^ τ) ^ 2)) τ := by
    convert (hasDerivAt_inv hτ.ne').mul hquot_d using 1
    simp [one_div]
  have hfun : switchingGainCont Q c c0 =
      fun x : ℝ ↦ (Q * (c0 / (1 - c))) * (x⁻¹ * ((1 - c ^ x) / (1 + c ^ x))) := by
    ext x; dsimp only [switchingGainCont]; ring
  rw [hfun]
  exact hprod_d.const_mul (Q * (c0 / (1 - c)))

/-- Hyperbolic sine inequality $y \le \sinh(y)$ and $2y \le e^y - e^{-y}$ for $y \ge 0$, with
strict inequality for $y > 0$. -/
theorem sinh_ineq_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    y ≤ Real.sinh y ∧ 0 ≤ Real.exp y - Real.exp (-y) - 2 * y := by
  have h1 : y ≤ Real.sinh y := Real.self_le_sinh_iff.mpr hy
  exact ⟨h1, by rw [Real.sinh_eq] at h1; linarith⟩

theorem sinh_strict_ineq_of_pos {y : ℝ} (hy : 0 < y) :
    y < Real.sinh y ∧ 0 < Real.exp y - Real.exp (-y) - 2 * y := by
  have h1 : y < Real.sinh y := Real.self_lt_sinh_iff.mpr hy
  exact ⟨h1, by rw [Real.sinh_eq] at h1; linarith⟩

/-- Strict decrease of `switchingGainCont Q c c0` on $(0, \infty)$ when $Q > 0$, $0 < c < 1$, and
$c^0 > 0$. -/
theorem strictAntiOn_switchingGainCont {Q c c0 : ℝ} (hQ : 0 < Q) (hc_pos : 0 < c)
    (hc1 : c < 1) (hc0_pos : 0 < c0) :
    StrictAntiOn (switchingGainCont Q c c0) (Set.Ioi 0) := by
  have hderiv_neg (τ : ℝ) (hτ : τ ∈ Set.Ioi (0 : ℝ)) :
      deriv (switchingGainCont Q c c0) τ < 0 := by
    have hτ_pos : 0 < τ := hτ
    rw [(hasDerivAt_switchingGainCont Q hc_pos c0 hτ_pos).deriv]
    have hlog_neg : Real.log c < 0 := Real.log_neg hc_pos hc1
    let y : ℝ := -Real.log c * τ
    have hy_pos : 0 < y := mul_pos (neg_pos.mpr hlog_neg) hτ_pos
    have hsinh := (sinh_strict_ineq_of_pos hy_pos).2
    have hexp_neg : Real.exp (-y) = c ^ τ := by
      have hneg_y : -y = Real.log c * τ := by dsimp only [y]; ring
      rw [hneg_y, Real.rpow_def_of_pos hc_pos]
    have hexp_mul : Real.exp y * c ^ τ = 1 := by
      rw [← hexp_neg, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcτ_pos : 0 < c ^ τ := Real.rpow_pos_of_pos hc_pos τ
    have hnum_pos : 0 < (1 - c ^ τ) * (1 + c ^ τ) + 2 * Real.log c * τ * c ^ τ := by
      have hmul := mul_pos hsinh hcτ_pos
      have hrew : (Real.exp y - Real.exp (-y) - 2 * y) * c ^ τ =
          Real.exp y * c ^ τ - Real.exp (-y) * c ^ τ + 2 * Real.log c * τ * c ^ τ := by
        dsimp only [y]; ring
      rw [hrew, hexp_mul, hexp_neg] at hmul
      nlinarith
    have hden_pos : 0 < τ ^ 2 * (1 + c ^ τ) ^ 2 := by positivity
    have hcomb : -(1 / τ ^ 2) * ((1 - c ^ τ) / (1 + c ^ τ)) +
        (1 / τ) * ((-2 * Real.log c * c ^ τ) / (1 + c ^ τ) ^ 2) =
        -((1 - c ^ τ) * (1 + c ^ τ) + 2 * Real.log c * τ * c ^ τ) /
          (τ ^ 2 * (1 + c ^ τ) ^ 2) := by
      have h1 : τ ≠ 0 := hτ_pos.ne'
      have h2 : 1 + c ^ τ ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [hcomb]
    exact mul_neg_of_pos_of_neg (mul_pos hQ (div_pos hc0_pos (sub_pos.mpr hc1)))
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun τ hτ ↦
    hderiv_neg τ (by rwa [isOpen_Ioi.interior_eq] at hτ)
  intro τ hτ
  exact (hasDerivAt_switchingGainCont Q hc_pos c0 hτ).differentiableAt.continuousAt
    |>.continuousWithinAt

/-- Discrete strict decrease of `switchingAsymptoticGain Q c c0` over $T \ge 1$ for all
$c \in [0, 1)$, $Q > 0$, and $c^0 > 0$. -/
theorem switchingAsymptoticGain_strictAnti {Q c c0 : ℝ} (hQ : 0 < Q) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hc0_pos : 0 < c0) {T₁ T₂ : ℕ} (hT₁ : 1 ≤ T₁) (hT : T₁ < T₂) :
    switchingAsymptoticGain Q c c0 T₂ < switchingAsymptoticGain Q c c0 T₁ := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hT₁_ne : T₁ ≠ 0 := by omega
    have hT₂_ne : T₂ ≠ 0 := by omega
    simp only [switchingAsymptoticGain, zero_pow hT₁_ne, zero_pow hT₂_ne, sub_zero, add_zero,
      div_one, mul_one]
    have hinv : (T₂ : ℝ)⁻¹ < (T₁ : ℝ)⁻¹ :=
      inv_strictAnti₀ (by exact_mod_cast hT₁ : (0 : ℝ) < T₁) (by exact_mod_cast hT)
    have hpos : 0 < Q * c0 := mul_pos hQ hc0_pos
    nlinarith
  · rw [← switchingGainCont_natCast, ← switchingGainCont_natCast]
    exact strictAntiOn_switchingGainCont hQ hc_pos hc1 hc0_pos
      (by exact_mod_cast hT₁ : (0 : ℝ) < T₁)
      (by exact_mod_cast (Nat.zero_lt_of_lt hT) : (0 : ℝ) < T₂)
      (by exact_mod_cast hT)

/-- Closed-form evaluation at the optimal period $T = 1$: asymptotic bounds
$\frac{c c^0}{1 - c^2}$ and $\frac{c^0}{1 - c^2}$, value $V(1) = \frac{Q c^0}{1 + c}$, and strict
sub-optimality of every period $T \ge 2$. -/
theorem switchingAsymptoticGain_unique_max_one {Q c c0 : ℝ} (hQ : 0 < Q) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hc0_pos : 0 < c0) :
    periodicLimInf c c0 1 = c * c0 / (1 - c ^ 2) ∧
      periodicLimSup c c0 1 = c0 / (1 - c ^ 2) ∧
      switchingAsymptoticGain Q c c0 1 = Q * c0 / (1 + c) ∧
      ∀ T : ℕ, 2 ≤ T → switchingAsymptoticGain Q c c0 T < Q * c0 / (1 + c) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.ne'
  have h1pc : 1 + c ≠ 0 := by linarith
  have h1c2 : 1 - c ^ 2 = (1 + c) * (1 - c) := by ring
  have hinf : periodicLimInf c c0 1 = c * c0 / (1 - c ^ 2) := by
    rw [periodicLimInf_def, pow_one, h1c2]; field_simp [h1c, h1pc]
  have hsup : periodicLimSup c c0 1 = c0 / (1 - c ^ 2) := by
    rw [periodicLimSup_def, pow_one, h1c2]; field_simp [h1c, h1pc]
  have hv1 : switchingAsymptoticGain Q c c0 1 = Q * c0 / (1 + c) := by
    dsimp only [switchingAsymptoticGain]; simp only [Nat.cast_one, inv_one, mul_one, pow_one]
    field_simp [h1c, h1pc]
  refine ⟨hinf, hsup, hv1, fun T hT ↦ ?_⟩
  rw [← hv1]
  exact switchingAsymptoticGain_strictAnti hQ hc0 hc1 hc0_pos le_rfl hT

/-- Comparative statics of the optimal average gain $V^\star = \frac{Q c^0}{1 + c}$: strictly
decreasing in $c \in [0, 1)$ for fixed $Q > 0$ and $c^0 > 0$. -/
theorem optimalSwitchingGain_strictAnti_peer {Q c0 : ℝ} (hQ : 0 < Q) (hc0_pos : 0 < c0) :
    StrictAntiOn (fun c : ℝ ↦ switchingAsymptoticGain Q c c0 1) (Set.Ico 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  dsimp only
  rw [(switchingAsymptoticGain_unique_max_one hQ hc₁.1 hc₁.2 hc0_pos).2.2.1,
    (switchingAsymptoticGain_unique_max_one hQ hc₂.1 hc₂.2 hc0_pos).2.2.1]
  exact div_lt_div_of_pos_left (mul_pos hQ hc0_pos) (by linarith [hc₁.1]) (by linarith)

/-- Concrete counterexample on `scalarLinearFeatureMeasure (1/2)` at $Q = 2$, $c = 1/2$,
$c^0 = 1/2$, $T = 1$: `IsLinearMeanFieldSetup` holds, the actual Cesàro average switching gain
converges to $2/3$, whereas the $Q$-omitted formula $\frac{c^0}{1 + c}$ evaluates to
$1/3 \neq 2/3$. -/
theorem switchingAsymptoticGain_erratum :
    let Q : ℝ := 2
    let c : ℝ := 1 / 2
    let c0 : ℝ := 1 / 2
    let omittedFormula : ℝ := c0 / (1 + c)
    IsLinearMeanFieldSetup (scalarLinearFeatureMeasure c0)
        (Matrix.of fun _ _ : Fin 1 ↦ c) (Matrix.of fun _ _ : Fin 1 ↦ c0) id ∧
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 t,
          Q * |periodicMkvSeq c c0 1 s - periodicMkvSeq c c0 1 (s - 1)|)
        atTop (𝓝 (2 / 3)) ∧
      switchingAsymptoticGain Q c c0 1 = 2 / 3 ∧
      omittedFormula = 1 / 3 ∧
      switchingAsymptoticGain Q c c0 1 ≠ omittedFormula := by
  intro Q c c0 omittedFormula
  have hlin := isLinearMeanFieldSetup_scalarLinearFeatureMeasure (c := c) (c0 := c0)
    (by norm_num) (by norm_num) (by norm_num)
  have hv1 : switchingAsymptoticGain Q c c0 1 = 2 / 3 := by
    norm_num [switchingAsymptoticGain, Q, c, c0]
  have htend := tendsto_cesaro_switching_gain Q (c := c) (c0 := c0)
    (by norm_num) (by norm_num) (by norm_num) (T := 1) le_rfl
  rw [hv1] at htend
  have homit : omittedFormula = 1 / 3 := by norm_num [omittedFormula, c, c0]
  exact ⟨hlin, htend, hv1, homit, by rw [hv1, homit]; norm_num⟩

end OptimalSwitching

/-! ### Subsection 5.2: Snowball effect and social inertia -/

section SnowballAndInertia

/-- Snowball effect on asymptotic peaks: for fixed $c^0 > 0$ and any period $T \in \mathbb{N}$,
the asymptotic upper oscillation bound $c \mapsto P^{\max}_\infty(c)$ is strictly increasing on
$[0, 1)$. -/
theorem strictMonoOn_periodicLimSup_peer {c0 : ℝ} (hc0_pos : 0 < c0) (T : ℕ) :
    StrictMonoOn (fun c : ℝ ↦ periodicLimSup c c0 T) (Set.Ico 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  dsimp only
  have hc₂_pos : 0 < c₂ := lt_of_le_of_lt hc₁.1 hc₁₂
  have hden2 : 0 < (1 + c₂ ^ T) * (1 - c₂) :=
    mul_pos (by linarith [pow_nonneg hc₂.1 T]) (sub_pos.mpr hc₂.2)
  have hsum_le : (∑ i ∈ Finset.range T, c₂ ^ i * c₁ ^ (T - 1 - i)) ≤
      ∑ i ∈ Finset.range T, c₂ ^ i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (pow_nonneg hc₂.1 i)
      (pow_le_one₀ hc₁.1 hc₁.2.le)
  have hgeom_diff :
      c₂ ^ T - c₁ ^ T = (c₂ - c₁) * ∑ i ∈ Finset.range T, c₂ ^ i * c₁ ^ (T - 1 - i) := by
    rw [mul_comm, geom_sum₂_mul]
  have hgeom_c2 : (1 - c₂) * ∑ i ∈ Finset.range T, c₂ ^ i = 1 - c₂ ^ T := by
    rw [mul_comm, ← neg_sub c₂ 1, mul_neg, geom_sum_mul, neg_sub]
  have hprod_le : (1 - c₂) * (c₂ ^ T - c₁ ^ T) ≤ (c₂ - c₁) * (1 - c₂ ^ T) := by
    calc
      (1 - c₂) * (c₂ ^ T - c₁ ^ T) =
          (c₂ - c₁) * ((1 - c₂) * ∑ i ∈ Finset.range T, c₂ ^ i * c₁ ^ (T - 1 - i)) := by
        rw [hgeom_diff]; ring
      _ ≤ (c₂ - c₁) * ((1 - c₂) * ∑ i ∈ Finset.range T, c₂ ^ i) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hc₂.2.le))
          (sub_nonneg.mpr hc₁₂.le)
      _ = (c₂ - c₁) * (1 - c₂ ^ T) := by rw [hgeom_c2]
  have hden_lt : (1 + c₂ ^ T) * (1 - c₂) < (1 + c₁ ^ T) * (1 - c₁) := by
    have hid : (1 + c₁ ^ T) * (1 - c₁) - (1 + c₂ ^ T) * (1 - c₂) =
        (c₂ - c₁) * (1 + c₁ ^ T) - (1 - c₂) * (c₂ ^ T - c₁ ^ T) := by ring
    have hpos : 0 < (c₂ - c₁) * (c₁ ^ T + c₂ ^ T) :=
      mul_pos (sub_pos.mpr hc₁₂) (add_pos_of_nonneg_of_pos (pow_nonneg hc₁.1 T)
        (pow_pos hc₂_pos T))
    linarith
  have hrew {c : ℝ} (hc0' : 0 ≤ c) (hc1' : c < 1) :
      periodicLimSup c c0 T = c0 / ((1 + c ^ T) * (1 - c)) := by
    rw [periodicLimSup_def]
    have h1 : 1 + c ^ T ≠ 0 := by linarith [pow_nonneg hc0' T]
    have h2 : 1 - c ≠ 0 := sub_ne_zero.mpr hc1'.ne'
    field_simp [h1, h2]
  rw [hrew hc₁.1 hc₁.2, hrew hc₂.1 hc₂.2]
  exact div_lt_div_of_pos_left hc0_pos hden2 hden_lt

/-- Pointwise monotonicity of `periodicMkvSeq` in the peer-influence parameter $c \ge 0$ at every
time step $t \in \mathbb{N}$. -/
theorem monotoneOn_periodicMkvSeq_peer {c0 : ℝ} (hc0_nonneg : 0 ≤ c0) (T t : ℕ) :
    MonotoneOn (fun c : ℝ ↦ periodicMkvSeq c c0 T t) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ _ hc₁₂
  dsimp only
  rw [periodicMkvSeq_eq_sum, periodicMkvSeq_eq_sum]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc₁ hc₁₂ s) (mul_nonneg hc0_nonneg (opinionVal_nonneg _))

/-- Snowball effect on finite-time oscillation peaks: every local maximum $P^{\max}_k$ with
$T \ge 2$ or $k \ge 1$ is strictly increasing in $c \in [0, 1)$ when $c^0 > 0$. -/
theorem strictMonoOn_periodicMaxSeq_peer {c0 : ℝ} (hc0_pos : 0 < c0) {T k : ℕ}
    (hT : 1 ≤ T) (hkT : 2 ≤ T ∨ 1 ≤ k) :
    StrictMonoOn (fun c : ℝ ↦ periodicMaxSeq c c0 T k) (Set.Ico 0 1) := by
  intro c₁ hc₁ c₂ _ hc₁₂
  dsimp only
  rw [periodicMaxSeq_def, periodicMaxSeq_def, periodicMkvSeq_eq_sum, periodicMkvSeq_eq_sum]
  have ht2 : 2 ≤ (2 * k + 1) * T := by
    rcases hkT with hT2 | hk1 <;> nlinarith
  refine Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc₁.1 hc₁₂.le s) (mul_nonneg hc0_pos.le (opinionVal_nonneg _))) ?_
  refine ⟨(2 * k + 1) * T - 1, Finset.mem_range.mpr (by omega), ?_⟩
  have hsub0 : (2 * k + 1) * T - 1 - ((2 * k + 1) * T - 1) = 0 := Nat.sub_self _
  have hop1 : opinionVal (fadsInfluencerTrajectory T 0 0) = 1 := by
    simp [fadsInfluencerTrajectory_apply, Nat.zero_div]
  rw [hsub0, hop1, mul_one]
  exact mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hc₁₂ hc₁.1 (by omega : (2 * k + 1) * T - 1 ≠ 0)) hc0_pos

/-- Normalized progress across an active (min-to-max) half-cycle has strictly positive denominator
and equals $\frac{1 - c^t}{1 - c^T}$, independent of $c^0$ and the cycle index $k$. -/
theorem halfCycleActiveTransitionRatio {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_pos : 0 < c0)
    {T : ℕ} (hT : 1 ≤ T) (k : ℕ) {t : ℕ} (ht : t ≤ T) :
    0 < periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k ∧
      (periodicMkvSeq c c0 T (2 * k * T + t) - periodicMinSeq c c0 T k) /
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k) =
        (1 - c ^ t) / (1 - c ^ T) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h1cT_pos : 0 < 1 - c ^ T := sub_pos.mpr (pow_lt_one₀ hc0 hc1 (by omega))
  have hgap_pos : 0 < c0 / (1 - c) - periodicMkvSeq c c0 T (2 * k * T) := by
    have hmin := periodicMinSeq_eq hc0 hc1 c0 T k
    rw [periodicMinSeq_def, periodicLimInf_def] at hmin
    rw [hmin]
    have hlt : (1 - c ^ (2 * k * T)) * (c ^ T / (1 + c ^ T)) < 1 := by
      have hle1 : 1 - c ^ (2 * k * T) ≤ 1 := by linarith [pow_nonneg hc0 (2 * k * T)]
      have hlt2 : c ^ T / (1 + c ^ T) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hnonneg : 0 ≤ c ^ T / (1 + c ^ T) := div_nonneg (pow_nonneg hc0 T) (by positivity)
      exact (mul_le_of_le_one_left hnonneg hle1).trans_lt hlt2
    have hpos : 0 < c0 / (1 - c) := div_pos hc0_pos h1c
    nlinarith
  have hnum : periodicMkvSeq c c0 T (2 * k * T + t) - periodicMinSeq c c0 T k =
      (1 - c ^ t) * (c0 / (1 - c) - periodicMkvSeq c c0 T (2 * k * T)) := by
    rw [periodicMkvSeq_active_step hc1.ne c0 T k ht, periodicMinSeq_def]; ring
  have hden : periodicMaxSeq c c0 T k - periodicMinSeq c c0 T k =
      (1 - c ^ T) * (c0 / (1 - c) - periodicMkvSeq c c0 T (2 * k * T)) := by
    rw [periodicMaxSeq_eq_rec hc1.ne c0 T k, periodicMinSeq_def]; ring
  exact ⟨by rw [hden]; exact mul_pos h1cT_pos hgap_pos,
    by rw [hnum, hden, mul_div_mul_right _ _ hgap_pos.ne']⟩

/-- Normalized progress across an inactive (max-to-min) half-cycle has strictly positive
denominator and equals $\frac{1 - c^t}{1 - c^T}$. -/
theorem halfCycleInactiveTransitionRatio {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_pos : 0 < c0)
    {T : ℕ} (hT : 1 ≤ T) (k : ℕ) {t : ℕ} (ht : t ≤ T) :
    0 < periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1) ∧
      (periodicMaxSeq c c0 T k - periodicMkvSeq c c0 T ((2 * k + 1) * T + t)) /
          (periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1)) =
        (1 - c ^ t) / (1 - c ^ T) := by
  have h1cT_pos : 0 < 1 - c ^ T := sub_pos.mpr (pow_lt_one₀ hc0 hc1 (by omega))
  have hmax_pos : 0 < periodicMkvSeq c c0 T ((2 * k + 1) * T) := by
    have h0 : 0 < periodicMaxSeq c c0 T 0 := by
      rw [periodicMaxSeq_eq_rec hc1.ne c0 T 0, periodicMinSeq_zero, mul_zero, zero_add]
      exact mul_pos h1cT_pos (div_pos hc0_pos (sub_pos.mpr hc1))
    rw [← periodicMaxSeq_def]
    exact h0.trans_le (monotone_periodicMaxSeq hc0 hc1 hc0_pos.le T (Nat.zero_le k))
  have hnum : periodicMaxSeq c c0 T k - periodicMkvSeq c c0 T ((2 * k + 1) * T + t) =
      (1 - c ^ t) * periodicMkvSeq c c0 T ((2 * k + 1) * T) := by
    rw [periodicMkvSeq_inactive_step c c0 T k ht, periodicMaxSeq_def]; ring
  have hden : periodicMaxSeq c c0 T k - periodicMinSeq c c0 T (k + 1) =
      (1 - c ^ T) * periodicMkvSeq c c0 T ((2 * k + 1) * T) := by
    rw [periodicMinSeq_succ_eq_rec c c0 T k, periodicMaxSeq_def]; ring
  exact ⟨by rw [hden]; exact mul_pos h1cT_pos hmax_pos,
    by rw [hnum, hden, mul_div_mul_right _ _ hmax_pos.ne']⟩

/-- Social inertia (transition speed): for every intermediate step $0 < t < T$, the half-cycle
transition fraction $c \mapsto \frac{1 - c^t}{1 - c^T}$ is strictly decreasing on $[0, 1)$. -/
theorem strictAntiOn_halfCycleTransitionRatio {t T : ℕ} (ht : 0 < t) (htT : t < T) :
    StrictAntiOn (fun c : ℝ ↦ (1 - c ^ t) / (1 - c ^ T)) (Set.Ico 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  dsimp only
  let A (c : ℝ) : ℝ := ∑ i ∈ Finset.range t, c ^ i
  let B (c : ℝ) : ℝ := ∑ u ∈ Finset.range (T - t), c ^ (t + u)
  have hA_pos {c : ℝ} (hc : 0 ≤ c) : 0 < A c := by
    have h0 : (1 : ℝ) ≤ ∑ i ∈ Finset.range t, c ^ i := by
      simpa using Finset.single_le_sum (fun i _ ↦ pow_nonneg hc i) (Finset.mem_range.mpr ht)
    linarith
  have hAB_pos {c : ℝ} (hc : 0 ≤ c) : 0 < A c + B c :=
    add_pos_of_pos_of_nonneg (hA_pos hc) (Finset.sum_nonneg fun u _ ↦ pow_nonneg hc _)
  have hratio {c : ℝ} (hc : c < 1) : (1 - c ^ t) / (1 - c ^ T) = A c / (A c + B c) := by
    have hAB : A c + B c = ∑ j ∈ Finset.range T, c ^ j := by
      dsimp only [A, B]
      rw [← Finset.sum_range_add, show t + (T - t) = T by omega]
    rw [hAB]
    have h1 : 1 - c ^ t = (1 - c) * A c := by
      dsimp only [A]; rw [mul_comm, ← neg_sub c 1, mul_neg, geom_sum_mul, neg_sub]
    have h2 : 1 - c ^ T = (1 - c) * ∑ j ∈ Finset.range T, c ^ j := by
      rw [mul_comm, ← neg_sub c 1, mul_neg, geom_sum_mul, neg_sub]
    rw [h1, h2, mul_div_mul_left _ _ (sub_ne_zero.mpr hc.ne')]
  rw [hratio hc₁.2, hratio hc₂.2, div_lt_div_iff₀ (hAB_pos hc₂.1) (hAB_pos hc₁.1)]
  suffices hcross : A c₂ * B c₁ < A c₁ * B c₂ by linarith
  dsimp only [A, B]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr ht, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hi_lt := Finset.mem_range.mp hi
    have h1 : c₂ ^ i * c₁ ^ (t + u) = (c₁ * c₂) ^ i * c₁ ^ (t + u - i) := by
      conv_lhs => rw [show t + u = i + (t + u - i) by omega, pow_add]
      rw [mul_pow]; ring
    have h2 : c₁ ^ i * c₂ ^ (t + u) = (c₁ * c₂) ^ i * c₂ ^ (t + u - i) := by
      conv_lhs => rw [show t + u = i + (t + u - i) by omega, pow_add]
      rw [mul_pow]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁.1 hc₁₂.le _)
      (pow_nonneg (mul_nonneg hc₁.1 hc₂.1) i)
  · rw [pow_zero, pow_zero, one_mul, one_mul]
    refine Finset.sum_lt_sum (fun u _ ↦ pow_le_pow_left₀ hc₁.1 hc₁₂.le _)
      ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simpa using pow_lt_pow_left₀ hc₁₂ hc₁.1 (by omega : t ≠ 0)

/-- Multi-cycle relative convergence gap for oscillation peaks:
$\frac{P^{\max}_\infty - P^{\max}_k}{P^{\max}_\infty} = c^{(2k+2)T}$. -/
theorem periodicLimSup_relGap_eq {c c0 : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hc0_pos : 0 < c0)
    (T k : ℕ) :
    (periodicLimSup c c0 T - periodicMaxSeq c c0 T k) / periodicLimSup c c0 T =
      c ^ ((2 * k + 2) * T) := by
  rw [periodicMaxSeq_eq hc0 hc1 c0 T k]
  have hpos : 0 < periodicLimSup c c0 T := by
    rw [periodicLimSup_def]
    exact mul_pos (div_pos zero_lt_one (by positivity)) (div_pos hc0_pos (sub_pos.mpr hc1))
  field_simp [hpos.ne']; ring

/-- Multi-cycle relative convergence gap for oscillation troughs when $c > 0$:
$\frac{P^{\min}_\infty - P^{\min}_k}{P^{\min}_\infty} = c^{2kT}$. -/
theorem periodicLimInf_relGap_eq {c c0 : ℝ} (hc_pos : 0 < c) (hc1 : c < 1) (hc0_pos : 0 < c0)
    (T k : ℕ) :
    (periodicLimInf c c0 T - periodicMinSeq c c0 T k) / periodicLimInf c c0 T =
      c ^ (2 * k * T) := by
  rw [periodicMinSeq_eq hc_pos.le hc1 c0 T k]
  have hpos : 0 < periodicLimInf c c0 T := by
    rw [periodicLimInf_def]
    exact mul_pos (div_pos (pow_pos hc_pos T) (by positivity)) (div_pos hc0_pos (sub_pos.mpr hc1))
  field_simp [hpos.ne']; ring

/-- Social inertia (slower multi-cycle convergence): for every cycle index $k \in \mathbb{N}$ and
$T \ge 1$, the relative peak gap $\frac{P^{\max}_\infty - P^{\max}_k}{P^{\max}_\infty}$ is strictly
increasing in $c \in [0, 1)$. -/
theorem strictMonoOn_periodicLimSup_relGap {c0 : ℝ} (hc0_pos : 0 < c0) {T : ℕ} (hT : 1 ≤ T)
    (k : ℕ) :
    StrictMonoOn
      (fun c : ℝ ↦ (periodicLimSup c c0 T - periodicMaxSeq c c0 T k) / periodicLimSup c c0 T)
      (Set.Ico 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  dsimp only
  rw [periodicLimSup_relGap_eq hc₁.1 hc₁.2 hc0_pos T k,
    periodicLimSup_relGap_eq hc₂.1 hc₂.2 hc0_pos T k]
  exact pow_lt_pow_left₀ hc₁₂ hc₁.1 (by nlinarith : (2 * k + 2) * T ≠ 0)

/-- Social inertia for oscillation troughs: for every cycle index $k \ge 1$ and $T \ge 1$, the
relative trough gap $\frac{P^{\min}_\infty - P^{\min}_k}{P^{\min}_\infty}$ is strictly increasing
in $c \in (0, 1)$. -/
theorem strictMonoOn_periodicLimInf_relGap {c0 : ℝ} (hc0_pos : 0 < c0) {T k : ℕ}
    (hT : 1 ≤ T) (hk : 1 ≤ k) :
    StrictMonoOn
      (fun c : ℝ ↦ (periodicLimInf c c0 T - periodicMinSeq c c0 T k) / periodicLimInf c c0 T)
      (Set.Ioo 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hc₁₂
  dsimp only
  rw [periodicLimInf_relGap_eq hc₁.1 hc₁.2 hc0_pos T k,
    periodicLimInf_relGap_eq hc₂.1 hc₂.2 hc0_pos T k]
  exact pow_lt_pow_left₀ hc₁₂ hc₁.1.le (by nlinarith : 2 * k * T ≠ 0)

end SnowballAndInertia

end Papers.arxiv_2306_16553
