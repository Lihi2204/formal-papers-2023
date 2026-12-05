module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark, "Analysing the
   impact of bottom friction on shallow water waves over idealised bottom topographies",
   arXiv:2304.14584 (v1), https://arxiv.org/abs/2304.14584, DOI:
   https://doi.org/10.1080/03091929.2023.2204430. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Real Power Series Calculus, Identity Principle, and Analytic ODE Recurrences

Supporting real-analytic power series lemmas (Abel's disk convergence, termwise differentiation,
Cauchy products, coefficient uniqueness, real power series expansions from complex holomorphy and
`AnalyticAt`, and Taylor/Adomian coefficient recurrence equivalence and local summability for the
reduced `tan_u` ODE system `eq:ODE_tan_u`) for the formalization of Chang Liu and Antwan D. Clark,
*Analysing the impact of bottom friction on shallow water waves over idealised bottom topographies*
(`arXiv:2304.14584v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_14584

open Filter
open scoped Topology

private lemma exists_abs_mul_pow_le {a : ℕ → ℝ} {s : ℝ}
    (hs : Summable fun n ↦ a n * s ^ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, |a n * s ^ n| ≤ M := by
  have h0 : Tendsto (fun n ↦ ‖a n * s ^ n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1 + ∑ i ∈ Finset.range N, |a i * s ^ i|, by positivity, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : |a n * s ^ n| ≤ ∑ i ∈ Finset.range N, |a i * s ^ i| :=
      Finset.single_le_sum (f := fun i ↦ |a i * s ^ i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
    linarith
  · have hle : |a n * s ^ n| < 1 := by simpa [Real.norm_eq_abs] using hN n (not_lt.mp hn)
    have hsum : 0 ≤ ∑ i ∈ Finset.range N, |a i * s ^ i| :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith

private lemma exists_mem_of_isOpen_abs_lt {T : Set ℝ} (hTo : IsOpen T)
    (hT0 : (0 : ℝ) ∈ T) {t : ℝ} (ht : t ∈ T) :
    ∃ s ∈ T, |t| < |s| := by
  by_cases h0 : t = 0
  · subst h0
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hTo 0 hT0
    refine ⟨δ / 2, hδ (Metric.mem_ball.mpr ?_), ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]; linarith
    · rw [abs_zero, abs_of_pos (half_pos hδ0)]; exact half_pos hδ0
  · obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hTo t ht
    by_cases ht0 : 0 ≤ t
    · refine ⟨t + δ / 2, hδ (Metric.mem_ball.mpr ?_), ?_⟩
      · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ0)]; linarith
      · rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)]; linarith
    · have hlt : t < 0 := not_le.mp ht0
      refine ⟨t - δ / 2, hδ (Metric.mem_ball.mpr ?_), ?_⟩
      · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ0)]; linarith
      · rw [abs_of_neg hlt, abs_of_neg (by linarith)]; linarith

private lemma summable_norm_pow_of_summable_at {a : ℕ → ℝ} {s t : ℝ}
    (hs : Summable fun n ↦ a n * s ^ n) (ht : |t| < |s|) :
    Summable fun n ↦ ‖a n * t ^ n‖ := by
  obtain ⟨M, _, hM⟩ := exists_abs_mul_pow_le hs
  have hs_pos : 0 < |s| := lt_of_le_of_lt (abs_nonneg t) ht
  have hgeom : Summable fun n ↦ M * (|t| / |s|) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg (abs_nonneg t) (abs_nonneg s))
      ((div_lt_one hs_pos).mpr ht)).mul_left M
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_pow, mul_div_assoc',
    le_div_iff₀ (pow_pos hs_pos n)]
  calc
    |a n| * |t| ^ n * |s| ^ n = |a n * s ^ n| * |t| ^ n := by rw [abs_mul, abs_pow]; ring
    _ ≤ M * |t| ^ n := mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (abs_nonneg t) n)

/-- Summability of a real power series at any point strictly inside a convergent radius. -/
private lemma summable_pow_of_summable_at {a : ℕ → ℝ} {s t : ℝ}
    (hs : Summable fun n ↦ a n * s ^ n) (ht : |t| < |s|) :
    Summable fun n ↦ a n * t ^ n :=
  (summable_norm_pow_of_summable_at hs ht).of_norm

/-- Termwise differentiation of a real power series converging on an open set. -/
theorem hasDerivAt_tsum_pow_of_isOpen {a : ℕ → ℝ} {T : Set ℝ}
    (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T) (ha : ∀ t ∈ T, Summable fun n ↦ a n * t ^ n)
    (t : ℝ) (ht : t ∈ T) :
    Summable (fun n ↦ ((n + 1 : ℕ) : ℝ) * a (n + 1) * t ^ n) ∧
      HasDerivAt (fun τ ↦ ∑' n, a n * τ ^ n)
        (∑' n, ((n + 1 : ℕ) : ℝ) * a (n + 1) * t ^ n) t := by
  obtain ⟨s, hsT, hts⟩ := exists_mem_of_isOpen_abs_lt hTo hT0 ht
  obtain ⟨M, _, hM⟩ := exists_abs_mul_pow_le (ha s hsT)
  have hs_pos : 0 < |s| := lt_of_le_of_lt (abs_nonneg t) hts
  let r : ℝ := (|t| + |s|) / 2
  have hr_pos : 0 < r := by positivity
  have htr : |t| < r := by dsimp [r]; linarith
  have hrs : r < |s| := by dsimp [r]; linarith
  let q : ℝ := r / |s|
  have hq0 : 0 ≤ q := div_nonneg hr_pos.le hs_pos.le
  have hq1 : q < 1 := (div_lt_one hs_pos).mpr hrs
  have hq_norm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  let u : ℕ → ℝ := fun n ↦ (M / |s|) * ((n : ℝ) * q ^ (n - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine (((summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).add
      (summable_geometric_of_lt_one hq0 hq1)).mul_left (M / |s|)).congr fun k ↦ ?_
    dsimp [u]; push_cast; ring
  let g : ℕ → ℝ → ℝ := fun n τ ↦ a n * τ ^ n
  let g' : ℕ → ℝ → ℝ := fun n τ ↦ (n : ℝ) * a n * τ ^ (n - 1)
  have hg' : ∀ n (τ : ℝ), τ ∈ Set.Ioo (-r) r → ‖g' n τ‖ ≤ u n := by
    intro n τ hτ
    cases n with
    | zero => simp [g', u]
    | succ k =>
      have hτ_le : |τ| ≤ r := (abs_lt.mpr hτ).le
      have hMk : |a (k + 1)| * |s| ^ (k + 1) ≤ M := by
        simpa [abs_mul, abs_pow] using hM (k + 1)
      rw [Real.norm_eq_abs]
      dsimp [g', u, q]
      rw [abs_mul, abs_mul, abs_pow, Nat.cast_succ, abs_of_pos (Nat.cast_add_one_pos k),
        div_pow]
      have hdiv : M / |s| * (((k : ℝ) + 1) * (r ^ k / |s| ^ k)) =
          ((k : ℝ) + 1) * M * r ^ k / |s| ^ (k + 1) := by rw [pow_succ]; ring
      rw [hdiv, le_div_iff₀ (pow_pos hs_pos (k + 1))]
      calc
        ((k : ℝ) + 1) * |a (k + 1)| * |τ| ^ k * |s| ^ (k + 1)
          = ((k : ℝ) + 1) * (|a (k + 1)| * |s| ^ (k + 1)) * |τ| ^ k := by ring
        _ ≤ ((k : ℝ) + 1) * M * r ^ k := by gcongr
  have hderiv : HasDerivAt (fun τ ↦ ∑' n, a n * τ ^ n) (∑' n, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun n τ _ ↦ by
        simpa [g, g', mul_comm, mul_left_comm,
          mul_assoc] using (hasDerivAt_pow n τ).const_mul (a n))
      hg' ⟨by linarith, hr_pos⟩ (ha 0 hT0) (abs_lt.mp htr)
  have hg'_sum : Summable fun n ↦ g' n t := hu.of_norm_bounded (fun n ↦ hg' n t (abs_lt.mp htr))
  have htsum_eq : (∑' n, g' n t) = ∑' n, ((n + 1 : ℕ) : ℝ) * a (n + 1) * t ^ n := by
    rw [hg'_sum.tsum_eq_zero_add]; simp [g']
  rw [htsum_eq] at hderiv
  exact ⟨by simpa [g'] using (summable_nat_add_iff 1).mpr hg'_sum, hderiv⟩

/-- Cauchy product of two real power series converging on an open set. -/
theorem tsum_pow_mul_tsum_pow_of_isOpen {a b : ℕ → ℝ} {T : Set ℝ}
    (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    (ha : ∀ t ∈ T, Summable fun n ↦ a n * t ^ n)
    (hb : ∀ t ∈ T, Summable fun n ↦ b n * t ^ n) (t : ℝ) (ht : t ∈ T) :
    Summable (fun n ↦ (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * t ^ n) ∧
      (∑' n, a n * t ^ n) * (∑' n, b n * t ^ n) =
        ∑' n, (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * t ^ n := by
  obtain ⟨s, hsT, hts⟩ := exists_mem_of_isOpen_abs_lt hTo hT0 ht
  have ha_norm : Summable fun n ↦ ‖a n * t ^ n‖ :=
    summable_norm_pow_of_summable_at (ha s hsT) hts
  have hb_norm : Summable fun n ↦ ‖b n * t ^ n‖ :=
    summable_norm_pow_of_summable_at (hb s hsT) hts
  have hterm : ∀ n,
      (∑ j ∈ Finset.range (n + 1), (a j * t ^ j) * (b (n - j) * t ^ (n - j))) =
        (∑ j ∈ Finset.range (n + 1), a j * b (n - j)) * t ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      (a j * t ^ j) * (b (n - j) * t ^ (n - j))
        = (a j * b (n - j)) * (t ^ j * t ^ (n - j)) := by ring
      _ = (a j * b (n - j)) * t ^ (j + (n - j)) := by rw [← pow_add]
      _ = (a j * b (n - j)) * t ^ n := by rw [Nat.add_sub_cancel' hjn]
  have h1 := (summable_norm_sum_mul_range_of_summable_norm ha_norm hb_norm).of_norm
  have h2 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha_norm hb_norm
  simp_rw [hterm] at h1 h2
  exact ⟨h1, h2⟩

private lemma abs_mul_pow_succ_le {a M s t : ℝ} (k n : ℕ) (hM0 : 0 ≤ M) (hs : 0 < s)
    (ht0 : 0 < t) (hts : t ≤ s / 2) (hM : |a * s ^ (k + 1 + n)| ≤ M) :
    ‖a * t ^ (k + 1)‖ ≤ ((M / s ^ (n + 1)) * t) * (1 / 2 : ℝ) ^ k := by
  have hMk : |a| * s ^ (k + 1 + n) ≤ M := by
    simpa [abs_mul, abs_pow, abs_of_pos hs] using hM
  have hts_le : (t / s) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (div_nonneg ht0.le hs.le) ((div_le_iff₀ hs).mpr (by linarith)) k
  have halg : |a| * t ^ (k + 1) =
      (|a| * s ^ (k + 1 + n)) * (t / s ^ (n + 1)) * (t / s) ^ k := by
    have h1 : s ^ (k + 1 + n) = s ^ (n + 1) * s ^ k := by
      rw [show k + 1 + n = (n + 1) + k by omega, pow_add]
    rw [h1, div_pow, pow_succ]
    field_simp
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0, halg]
  calc
    (|a| * s ^ (k + 1 + n)) * (t / s ^ (n + 1)) * (t / s) ^ k
      ≤ M * (t / s ^ (n + 1)) * (1 / 2 : ℝ) ^ k := by gcongr
    _ = ((M / s ^ (n + 1)) * t) * (1 / 2 : ℝ) ^ k := by ring

/-- Identity principle: a real power series vanishing on `(-r, r)` has all zero coefficients. -/
theorem eq_zero_of_tsum_pow_eq_zero {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ t ∈ Set.Ioo (-r) r, Summable (fun n ↦ a n * t ^ n) ∧ (∑' n, a n * t ^ n) = 0) :
    ∀ n, a n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨M, hM0, hM⟩ := exists_abs_mul_pow_le (ha (r / 2) ⟨by linarith, by linarith⟩).1
    have hs_pos : 0 < r / 2 := half_pos hr
    let C : ℝ := 2 * M / (r / 2) ^ (n + 1)
    have hC0 : 0 ≤ C := by positivity
    have h_bound : ∀ t : ℝ, 0 < t → t < r / 4 → |a n| ≤ C * t := by
      intro t ht0 htr
      have ht_mem : t ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
      have hsum_t : Summable fun k ↦ a k * t ^ k := (ha t ht_mem).1
      have hhead : (∑ k ∈ Finset.range n, a k * t ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      have hsplit2 :
          (∑' k, a (k + n) * t ^ (k + n)) =
            a n * t ^ n + ∑' k, a (k + 1 + n) * t ^ (k + 1 + n) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using
          ((summable_nat_add_iff n).mpr hsum_t).tsum_eq_zero_add
      have h_geom : Summable fun k : ℕ ↦ ((M / (r / 2) ^ (n + 1)) * t) * (1 / 2 : ℝ) ^ k :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have h_le : ∀ k : ℕ, ‖a (k + 1 + n) * t ^ (k + 1)‖ ≤
          ((M / (r / 2) ^ (n + 1)) * t) * (1 / 2 : ℝ) ^ k :=
        fun k ↦ abs_mul_pow_succ_le k n hM0 hs_pos ht0 (by linarith) (hM (k + 1 + n))
      have h_tail_norm : Summable fun k ↦ ‖a (k + 1 + n) * t ^ (k + 1)‖ :=
        h_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le
      have h_factor :
          (∑' k, a (k + 1 + n) * t ^ (k + 1 + n)) =
            t ^ n * ∑' k, a (k + 1 + n) * t ^ (k + 1) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by rw [pow_add]; ring
      have h_eq0 : t ^ n * (a n + ∑' k, a (k + 1 + n) * t ^ (k + 1)) = 0 := by
        calc
          t ^ n * (a n + ∑' k, a (k + 1 + n) * t ^ (k + 1))
            = a n * t ^ n + ∑' k, a (k + 1 + n) * t ^ (k + 1 + n) := by
              rw [mul_add, h_factor, mul_comm (t ^ n) (a n)]
          _ = (∑ k ∈ Finset.range n, a k * t ^ k) + ∑' k, a (k + n) * t ^ (k + n) := by
            rw [← hsplit2, hhead, zero_add]
          _ = ∑' k, a k * t ^ k := hsum_t.sum_add_tsum_nat_add n
          _ = 0 := (ha t ht_mem).2
      have han_eq : a n = - ∑' k, a (k + 1 + n) * t ^ (k + 1) := by
        rcases mul_eq_zero.mp h_eq0 with htn | hsum0
        · exact absurd htn (pow_ne_zero n ht0.ne')
        · linarith
      calc
        |a n| = ‖∑' k, a (k + 1 + n) * t ^ (k + 1)‖ := by rw [han_eq, abs_neg, Real.norm_eq_abs]
        _ ≤ ∑' k, ‖a (k + 1 + n) * t ^ (k + 1)‖ := norm_tsum_le_tsum_norm h_tail_norm
        _ ≤ ∑' k : ℕ, ((M / (r / 2) ^ (n + 1)) * t) * (1 / 2 : ℝ) ^ k :=
          h_tail_norm.tsum_le_tsum h_le h_geom
        _ = ((M / (r / 2) ^ (n + 1)) * t) * (1 - (1 / 2 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = C * t := by dsimp [C]; ring
    by_contra han
    have han_pos : 0 < |a n| := abs_pos.mpr han
    let t : ℝ := min (r / 8) (|a n| / (2 * (C + 1)))
    have ht0 : 0 < t := lt_min (by positivity) (by positivity)
    have h1 : |a n| ≤ C * t := h_bound t ht0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h2 : C * t ≤ C * (|a n| / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
    have hC1 : 0 < C + 1 := by linarith
    have h3 : C * (|a n| / (2 * (C + 1))) ≤ |a n| / 2 := by
      calc
        C * (|a n| / (2 * (C + 1))) = (C / (C + 1)) * (|a n| / 2) := by field_simp
        _ ≤ 1 * (|a n| / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one hC1).mpr (by linarith)) (by positivity)
        _ = |a n| / 2 := one_mul _
    linarith

/-- Uniqueness of coefficients for two real power series agreeing on `(-r, r)`. -/
theorem eq_of_tsum_pow_eq {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ t ∈ Set.Ioo (-r) r, Summable fun n ↦ a n * t ^ n)
    (hb : ∀ t ∈ Set.Ioo (-r) r, Summable fun n ↦ b n * t ^ n)
    (hab : ∀ t ∈ Set.Ioo (-r) r, (∑' n, a n * t ^ n) = ∑' n, b n * t ^ n) :
    ∀ n, a n = b n := by
  have hdiff : ∀ t ∈ Set.Ioo (-r) r,
      Summable (fun n ↦ (a n - b n) * t ^ n) ∧ (∑' n, (a n - b n) * t ^ n) = 0 := by
    intro t ht
    simp_rw [sub_mul]
    exact ⟨(ha t ht).sub (hb t ht),
      by rw [(ha t ht).tsum_sub (hb t ht), sub_eq_zero.mpr (hab t ht)]⟩
  exact fun n ↦ sub_eq_zero.mp (eq_zero_of_tsum_pow_eq_zero hr hdiff n)

private lemma hasSum_cauchy_on_Ioo {f : ℂ → ℂ} {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf_ball : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r))
    (hfg : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → (f (t : ℂ)).re = g t) :
    ∃ a : ℕ → ℝ, ∀ t ∈ Set.Ioo (-r) r, HasSum (fun n ↦ a n * t ^ n) (g t) := by
  let r_nn : NNReal := ⟨r, hr.le⟩
  have hfps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 r_nn) 0 r_nn :=
    hf_ball.hasFPowerSeriesOnBall hr
  refine ⟨fun n ↦ (cauchyPowerSeries f 0 r_nn n fun _ ↦ 1).re, fun t ht ↦ ?_⟩
  have ht_eball : (t : ℂ) ∈ Metric.eball (0 : ℂ) r_nn := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (abs_lt.mpr ht)
  have hsum_re : HasSum
      (fun n : ℕ ↦ Complex.reCLM (cauchyPowerSeries f 0 r_nn n fun _ ↦ (t : ℂ) - 0))
      (Complex.reCLM (f (t : ℂ))) := Complex.reCLM.hasSum (hfps.hasSum_sub ht_eball)
  rw [Complex.reCLM_apply, hfg t ht] at hsum_re
  refine hsum_re.congr_fun fun n ↦ ?_
  have hsmul :
      (cauchyPowerSeries f 0 r_nn n fun _ : Fin n ↦ (t : ℂ)) =
        (t : ℂ) ^ n • (cauchyPowerSeries f 0 r_nn n fun _ : Fin n ↦ (1 : ℂ)) := by
    have h1 : (fun _ : Fin n ↦ (t : ℂ)) = fun _ : Fin n ↦ (t : ℂ) • (1 : ℂ) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [Complex.reCLM_apply, sub_zero, hsmul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, mul_comm]

/-- Existence of a real power series on `(-R, R)` for the real restriction of a function
holomorphic on every closed complex disk `closedBall 0 r` with `0 < r < R`. -/
theorem exists_powerSeries_of_differentiableOn_complex_ball {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} {g : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → r < R → DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r))
    (hfg : ∀ t : ℝ, t ∈ Set.Ioo (-R) R → (f (t : ℂ)).re = g t) :
    ∃ a : ℕ → ℝ, ∀ t ∈ Set.Ioo (-R) R, HasSum (fun n ↦ a n * t ^ n) (g t) := by
  have hR2_pos : 0 < R / 2 := half_pos hR
  obtain ⟨a, ha⟩ := hasSum_cauchy_on_Ioo hR2_pos (hf (R / 2) hR2_pos (half_lt_self hR))
    fun t ht ↦ hfg t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨a, fun t ht ↦ ?_⟩
  have ht_abs : |t| < R := abs_lt.mpr ht
  let r : ℝ := (|t| + R) / 2
  have hr_pos : 0 < r := by positivity
  have htr : |t| < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  obtain ⟨ar, har⟩ := hasSum_cauchy_on_Ioo hr_pos (hf r hr_pos hrR)
    fun τ hτ ↦ hfg τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let r₀ : ℝ := min r (R / 2)
  have hsub1 : ∀ τ ∈ Set.Ioo (-r₀) r₀, τ ∈ Set.Ioo (-r) r :=
    fun τ hτ ↦ ⟨by linarith [hτ.1, min_le_left r (R / 2)],
      by linarith [hτ.2, min_le_left r (R / 2)]⟩
  have hsub2 : ∀ τ ∈ Set.Ioo (-r₀) r₀, τ ∈ Set.Ioo (-(R / 2)) (R / 2) :=
    fun τ hτ ↦ ⟨by linarith [hτ.1, min_le_right r (R / 2)],
      by linarith [hτ.2, min_le_right r (R / 2)]⟩
  have har_eq : ∀ n, ar n = a n := eq_of_tsum_pow_eq (lt_min hr_pos hR2_pos)
    (fun τ hτ ↦ (har τ (hsub1 τ hτ)).summable)
    (fun τ hτ ↦ (ha τ (hsub2 τ hτ)).summable)
    (fun τ hτ ↦ (har τ (hsub1 τ hτ)).tsum_eq.trans (ha τ (hsub2 τ hτ)).tsum_eq.symm)
  simpa [har_eq] using har t (abs_lt.mp htr)

private lemma complex_cos_ne_zero_of_mem_closedBall {fBar r : ℝ} (hf : fBar ≠ 0)
    (hr : r < Real.pi / (2 * |fBar|)) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Complex.cos ((fBar : ℂ) * z) ≠ 0 := by
  have hz_re : |z.re| ≤ r :=
    (Complex.abs_re_le_norm z).trans (by simpa [Metric.mem_closedBall] using hz)
  have hf_pos : 0 < |fBar| := abs_pos.mpr hf
  have habs_lt : |fBar * z.re| < Real.pi / 2 := by
    calc
      |fBar * z.re| = |fBar| * |z.re| := abs_mul fBar z.re
      _ ≤ |fBar| * r := mul_le_mul_of_nonneg_left hz_re hf_pos.le
      _ < |fBar| * (Real.pi / (2 * |fBar|)) := mul_lt_mul_of_pos_left hr hf_pos
      _ = Real.pi / 2 := by field_simp
  have hsplit : (fBar : ℂ) * z = ((fBar * z.re : ℝ) : ℂ) + ((fBar * z.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast; ring
  have hre : (Complex.cos ((fBar : ℂ) * z)).re =
      Real.cos (fBar * z.re) * Real.cosh (fBar * z.im) := by
    rw [hsplit, Complex.cos_add_mul_I]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_sinh, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  intro hzero
  have hre0 : (Complex.cos ((fBar : ℂ) * z)).re = 0 := by simp [hzero]
  linarith [mul_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs_lt)) (Real.cosh_pos (fBar * z.im))]

private lemma differentiableOn_div_cos_of_mem {fBar R : ℝ} (hf : fBar ≠ 0)
    (hR : R = Real.pi / (2 * |fBar|)) {num : ℂ → ℂ} (hnum : Differentiable ℂ num) :
    ∀ r : ℝ, 0 < r → r < R →
      DifferentiableOn ℂ (fun z ↦ num z / Complex.cos ((fBar : ℂ) * z))
        (Metric.closedBall (0 : ℂ) r) := by
  subst hR
  exact fun r _ hrR ↦ DifferentiableOn.div hnum.differentiableOn
    ((Complex.differentiable_cos.comp (differentiable_id.const_mul (fBar : ℂ))).differentiableOn)
    fun z hz ↦ complex_cos_ne_zero_of_mem_closedBall hf hrR hz

/-- Power series expansions on `(-π / (2 |fBar|), π / (2 |fBar|))` for the tangent and
exponential-over-cosine forcing terms. -/
theorem exists_tan_and_exp_div_cos_powerSeries (fBar tauBar hInit : ℝ) (hf : fBar ≠ 0) :
    let R := Real.pi / (2 * |fBar|)
    ∃ ax ay c : ℕ → ℝ, ∀ t ∈ Set.Ioo (-R) R,
      HasSum (fun n ↦ ax n * t ^ n) (tauBar * Real.tan (fBar * t)) ∧
      HasSum (fun n ↦ ay n * t ^ n) (-fBar * Real.tan (fBar * t)) ∧
      HasSum (fun n ↦ c n * t ^ n) (hInit * Real.exp (tauBar * t) / Real.cos (fBar * t)) := by
  intro R
  have hf_pos : 0 < |fBar| := abs_pos.mpr hf
  have hR_pos : 0 < R := div_pos Real.pi_pos (by positivity)
  let fTan : ℂ → ℂ := fun z ↦ Complex.sin ((fBar : ℂ) * z) / Complex.cos ((fBar : ℂ) * z)
  have hfTan_diff :
      ∀ r : ℝ, 0 < r → r < R → DifferentiableOn ℂ fTan (Metric.closedBall (0 : ℂ) r) :=
    differentiableOn_div_cos_of_mem hf rfl
      (Complex.differentiable_sin.comp (differentiable_id.const_mul (fBar : ℂ)))
  have hfTan_re : ∀ t : ℝ, t ∈ Set.Ioo (-R) R → (fTan (t : ℂ)).re = Real.tan (fBar * t) := by
    intro t _
    dsimp [fTan]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div,
      Complex.ofReal_re, Real.tan_eq_sin_div_cos]
  obtain ⟨atan, hatan⟩ :=
    exists_powerSeries_of_differentiableOn_complex_ball hR_pos hfTan_diff hfTan_re
  let fExp : ℂ → ℂ :=
    fun z ↦ (hInit : ℂ) * Complex.exp ((tauBar : ℂ) * z) / Complex.cos ((fBar : ℂ) * z)
  have hfExp_diff :
      ∀ r : ℝ, 0 < r → r < R → DifferentiableOn ℂ fExp (Metric.closedBall (0 : ℂ) r) :=
    differentiableOn_div_cos_of_mem hf rfl
      ((Complex.differentiable_exp.comp
        (differentiable_id.const_mul (tauBar : ℂ))).const_mul (hInit : ℂ))
  have hfExp_re : ∀ t : ℝ, t ∈ Set.Ioo (-R) R →
      (fExp (t : ℂ)).re = hInit * Real.exp (tauBar * t) / Real.cos (fBar * t) := by
    intro t _
    dsimp [fExp]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos, ← Complex.ofReal_div, Complex.ofReal_re]
  obtain ⟨c, hc⟩ := exists_powerSeries_of_differentiableOn_complex_ball hR_pos hfExp_diff hfExp_re
  refine ⟨fun n ↦ tauBar * atan n, fun n ↦ -fBar * atan n, c, fun t ht ↦ ?_⟩
  exact ⟨by simpa [mul_assoc] using (hatan t ht).mul_left tauBar,
    by simpa [mul_assoc] using (hatan t ht).mul_left (-fBar), hc t ht⟩

/-- Local real power series expansion around `0` for any real-analytic function `g : ℝ → ℝ`. -/
theorem exists_hasSum_pow_of_analyticAt {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ r > 0, ∃ a : ℕ → ℝ, ∀ t ∈ Set.Ioo (-r) r, HasSum (fun n ↦ a n * t ^ n) (g t) := by
  obtain ⟨p, r_nn, hp⟩ := hg
  obtain ⟨r0, hr0_pos, hr0_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr_pos : 0 < (r0 : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr0_pos)
  refine ⟨(r0 : ℝ), hr_pos, fun n ↦ p n (fun _ ↦ (1 : ℝ)), fun t ht ↦ ?_⟩
  have ht_eball : t ∈ Metric.eball (0 : ℝ) r_nn := by
    rw [Metric.mem_eball, edist_zero_right]
    have htnorm : ‖t‖ < (r0 : ℝ) := by simpa [Real.norm_eq_abs] using abs_lt.mpr ht
    exact (eNorm_lt_coe.mpr (by exact_mod_cast htnorm)).trans hr0_lt
  refine (hp.hasSum_sub ht_eball).congr_fun fun n ↦ ?_
  have hsmul :
      (p n fun _ : Fin n ↦ t - 0) = t ^ n • (p n fun _ : Fin n ↦ (1 : ℝ)) := by
    have h1 : (fun _ : Fin n ↦ t - 0) = fun _ : Fin n ↦ t • (1 : ℝ) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin]
  rw [hsmul, smul_eq_mul, mul_comm]

/-- Taylor/Adomian coefficient recurrence for the reduced `tan_u` ODE system (`eq:ODE_tan_u`). -/
def IsTanUODECoeffRec (fBar tauBar : ℝ) (a₀ a₁ a₂ a₃ : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₀ (n + 1) =
    -(∑ j ∈ Finset.range (n + 1), a₀ j * a₂ (n - j)) - tauBar * a₀ n) ∧
  (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₁ (n + 1) =
    (if n = 0 then fBar * tauBar else 0) - ∑ j ∈ Finset.range (n + 1), a₁ j * a₂ (n - j)) ∧
  (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₂ (n + 1) =
    -fBar * a₁ n - (∑ j ∈ Finset.range (n + 1), a₂ j * a₂ (n - j)) -
      (if n = 0 then fBar ^ 2 else 0) - tauBar * a₂ n) ∧
  (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₃ (n + 1) =
    tauBar * a₃ n - ∑ j ∈ Finset.range (n + 1), a₃ j * a₂ (n - j))

/-- Unfolding equivalence for `IsTanUODECoeffRec`. -/
theorem isTanUODECoeffRec_iff (fBar tauBar : ℝ) (a₀ a₁ a₂ a₃ : ℕ → ℝ) :
    IsTanUODECoeffRec fBar tauBar a₀ a₁ a₂ a₃ ↔
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₀ (n + 1) =
        -(∑ j ∈ Finset.range (n + 1), a₀ j * a₂ (n - j)) - tauBar * a₀ n) ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₁ (n + 1) =
        (if n = 0 then fBar * tauBar else 0) - ∑ j ∈ Finset.range (n + 1), a₁ j * a₂ (n - j)) ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₂ (n + 1) =
        -fBar * a₁ n - (∑ j ∈ Finset.range (n + 1), a₂ j * a₂ (n - j)) -
          (if n = 0 then fBar ^ 2 else 0) - tauBar * a₂ n) ∧
      (∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * a₃ (n + 1) =
        tauBar * a₃ n - ∑ j ∈ Finset.range (n + 1), a₃ j * a₂ (n - j)) :=
  Iff.rfl

/-- Uniqueness of solutions to `IsTanUODECoeffRec` determined by their values at `n = 0`. -/
theorem eq_of_isTanUODECoeffRec {fBar tauBar : ℝ} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ → ℝ}
    (ha : IsTanUODECoeffRec fBar tauBar a₀ a₁ a₂ a₃)
    (hb : IsTanUODECoeffRec fBar tauBar b₀ b₁ b₂ b₃)
    (h0 : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0 ∧ a₂ 0 = b₂ 0 ∧ a₃ 0 = b₃ 0) :
    ∀ n : ℕ, a₀ n = b₀ n ∧ a₁ n = b₁ n ∧ a₂ n = b₂ n ∧ a₃ n = b₃ n := by
  rw [isTanUODECoeffRec_iff] at ha hb
  rcases ha with ⟨ha₀, ha₁, ha₂, ha₃⟩
  rcases hb with ⟨hb₀, hb₁, hb₂, hb₃⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · exact h0
    · have hm : m < m + 1 := Nat.lt_succ_self m
      have hconv : ∀ (u₁ u₂ : ℕ → ℝ),
          (∀ k < m + 1, u₁ k = u₂ k) →
          (∑ j ∈ Finset.range (m + 1), u₁ j * a₂ (m - j)) =
            ∑ j ∈ Finset.range (m + 1), u₂ j * b₂ (m - j) := by
        intro u₁ u₂ hu
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < m + 1 := Finset.mem_range.mp hj
        have hmj_lt : m - j < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m j)
        rw [hu j hj_lt, (ih (m - j) hmj_lt).2.2.1]
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      refine ⟨mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_,
        mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_⟩
      · rw [ha₀ m, hb₀ m, hconv a₀ b₀ fun k hk ↦ (ih k hk).1, (ih m hm).1]
      · rw [ha₁ m, hb₁ m, hconv a₁ b₁ fun k hk ↦ (ih k hk).2.1]
      · rw [ha₂ m, hb₂ m, hconv a₂ b₂ fun k hk ↦ (ih k hk).2.2.1,
          (ih m hm).2.1, (ih m hm).2.2.1]
      · rw [ha₃ m, hb₃ m, hconv a₃ b₃ fun k hk ↦ (ih k hk).2.2.2, (ih m hm).2.2.2]

private lemma summable_single_zero_pow (c t : ℝ) :
    Summable fun n : ℕ ↦ (if n = 0 then c else 0) * t ^ n := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
  simp [Finset.mem_singleton.not.mp hn]

private lemma tsum_single_zero_pow (c t : ℝ) :
    (∑' n : ℕ, (if n = 0 then c else 0) * t ^ n) = c := by
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

private lemma tan_u_rhs₀_tsum {tauBar : ℝ} {T : Set ℝ} (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    {a₀ a₂ : ℕ → ℝ} (hs₀ : ∀ t ∈ T, Summable fun n ↦ a₀ n * t ^ n)
    (hs₂ : ∀ t ∈ T, Summable fun n ↦ a₂ n * t ^ n) {t : ℝ} (ht : t ∈ T) :
    Summable (fun n ↦ (-(∑ j ∈ Finset.range (n + 1), a₀ j * a₂ (n - j)) - tauBar * a₀ n) *
        t ^ n) ∧
      (∑' n, (-(∑ j ∈ Finset.range (n + 1), a₀ j * a₂ (n - j)) - tauBar * a₀ n) * t ^ n) =
        -(∑' n, a₀ n * t ^ n) * (∑' n, a₂ n * t ^ n) - tauBar * (∑' n, a₀ n * t ^ n) := by
  obtain ⟨hcp, hprod⟩ := tsum_pow_mul_tsum_pow_of_isOpen hTo hT0 hs₀ hs₂ t ht
  have hterm : (fun n ↦ (-(∑ j ∈ Finset.range (n + 1), a₀ j * a₂ (n - j)) - tauBar * a₀ n) *
      t ^ n) = fun n ↦ -((∑ j ∈ Finset.range (n + 1), a₀ j * a₂ (n - j)) * t ^ n) -
        tauBar * (a₀ n * t ^ n) := by
    ext n; ring
  rw [hterm]
  have hs_sub := hcp.neg.sub ((hs₀ t ht).mul_left tauBar)
  refine ⟨hs_sub, ?_⟩
  rw [hcp.neg.tsum_sub ((hs₀ t ht).mul_left tauBar), tsum_neg, tsum_mul_left, ← hprod, neg_mul]

private lemma tan_u_rhs₁_tsum {fBar tauBar : ℝ} {T : Set ℝ} (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    {a₁ a₂ : ℕ → ℝ} (hs₁ : ∀ t ∈ T, Summable fun n ↦ a₁ n * t ^ n)
    (hs₂ : ∀ t ∈ T, Summable fun n ↦ a₂ n * t ^ n) {t : ℝ} (ht : t ∈ T) :
    Summable (fun n ↦ ((if n = 0 then fBar * tauBar else 0) -
        ∑ j ∈ Finset.range (n + 1), a₁ j * a₂ (n - j)) * t ^ n) ∧
      (∑' n, ((if n = 0 then fBar * tauBar else 0) -
        ∑ j ∈ Finset.range (n + 1), a₁ j * a₂ (n - j)) * t ^ n) =
        fBar * tauBar - (∑' n, a₁ n * t ^ n) * (∑' n, a₂ n * t ^ n) := by
  obtain ⟨hcp, hprod⟩ := tsum_pow_mul_tsum_pow_of_isOpen hTo hT0 hs₁ hs₂ t ht
  have hs_const := summable_single_zero_pow (fBar * tauBar) t
  simp_rw [sub_mul]
  refine ⟨hs_const.sub hcp, ?_⟩
  rw [hs_const.tsum_sub hcp, tsum_single_zero_pow, hprod]

private lemma tan_u_rhs₂_tsum {fBar tauBar : ℝ} {T : Set ℝ} (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    {a₁ a₂ : ℕ → ℝ} (hs₁ : ∀ t ∈ T, Summable fun n ↦ a₁ n * t ^ n)
    (hs₂ : ∀ t ∈ T, Summable fun n ↦ a₂ n * t ^ n) {t : ℝ} (ht : t ∈ T) :
    Summable (fun n ↦ (-fBar * a₁ n - (∑ j ∈ Finset.range (n + 1), a₂ j * a₂ (n - j)) -
        (if n = 0 then fBar ^ 2 else 0) - tauBar * a₂ n) * t ^ n) ∧
      (∑' n, (-fBar * a₁ n - (∑ j ∈ Finset.range (n + 1), a₂ j * a₂ (n - j)) -
        (if n = 0 then fBar ^ 2 else 0) - tauBar * a₂ n) * t ^ n) =
        -fBar * (∑' n, a₁ n * t ^ n) - (∑' n, a₂ n * t ^ n) ^ 2 - fBar ^ 2 -
          tauBar * (∑' n, a₂ n * t ^ n) := by
  obtain ⟨hcp, hprod⟩ := tsum_pow_mul_tsum_pow_of_isOpen hTo hT0 hs₂ hs₂ t ht
  have hs_a₁ := (hs₁ t ht).mul_left (-fBar)
  have hs_const := summable_single_zero_pow (fBar ^ 2) t
  have hs_a₂ := (hs₂ t ht).mul_left tauBar
  have hterm : (fun n ↦ (-fBar * a₁ n - (∑ j ∈ Finset.range (n + 1), a₂ j * a₂ (n - j)) -
      (if n = 0 then fBar ^ 2 else 0) - tauBar * a₂ n) * t ^ n) =
      fun n ↦ (-fBar * (a₁ n * t ^ n) -
        (∑ j ∈ Finset.range (n + 1), a₂ j * a₂ (n - j)) * t ^ n -
        (if n = 0 then fBar ^ 2 else 0) * t ^ n) - tauBar * (a₂ n * t ^ n) := by
    ext n; ring
  rw [hterm]
  have hs12 := hs_a₁.sub hcp
  have hs123 := hs12.sub hs_const
  refine ⟨hs123.sub hs_a₂, ?_⟩
  rw [hs123.tsum_sub hs_a₂, hs12.tsum_sub hs_const, hs_a₁.tsum_sub hcp,
    tsum_mul_left, tsum_mul_left, tsum_single_zero_pow, ← hprod, ← sq (∑' n, a₂ n * t ^ n)]

private lemma tan_u_rhs₃_tsum {tauBar : ℝ} {T : Set ℝ} (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T)
    {a₂ a₃ : ℕ → ℝ} (hs₂ : ∀ t ∈ T, Summable fun n ↦ a₂ n * t ^ n)
    (hs₃ : ∀ t ∈ T, Summable fun n ↦ a₃ n * t ^ n) {t : ℝ} (ht : t ∈ T) :
    Summable (fun n ↦ (tauBar * a₃ n - ∑ j ∈ Finset.range (n + 1), a₃ j * a₂ (n - j)) *
        t ^ n) ∧
      (∑' n, (tauBar * a₃ n - ∑ j ∈ Finset.range (n + 1), a₃ j * a₂ (n - j)) * t ^ n) =
        -(∑' n, a₃ n * t ^ n) * (∑' n, a₂ n * t ^ n) + tauBar * (∑' n, a₃ n * t ^ n) := by
  obtain ⟨hcp, hprod⟩ := tsum_pow_mul_tsum_pow_of_isOpen hTo hT0 hs₃ hs₂ t ht
  have hs_a₃ := (hs₃ t ht).mul_left tauBar
  have hterm : (fun n ↦ (tauBar * a₃ n - ∑ j ∈ Finset.range (n + 1), a₃ j * a₂ (n - j)) *
      t ^ n) = fun n ↦ tauBar * (a₃ n * t ^ n) -
        (∑ j ∈ Finset.range (n + 1), a₃ j * a₂ (n - j)) * t ^ n := by
    ext n; ring
  rw [hterm]
  refine ⟨hs_a₃.sub hcp, ?_⟩
  rw [hs_a₃.tsum_sub hcp, tsum_mul_left, ← hprod]
  ring

/-- Extracting `IsTanUODECoeffRec` from four convergent power series solving `eq:ODE_tan_u` on
an open set `T` containing `0`. -/
theorem isTanUODECoeffRec_of_hasDerivAt_tsum {fBar tauBar : ℝ} {T : Set ℝ}
    (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T) {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hs₀ : ∀ t ∈ T, Summable fun n ↦ a₀ n * t ^ n)
    (hs₁ : ∀ t ∈ T, Summable fun n ↦ a₁ n * t ^ n)
    (hs₂ : ∀ t ∈ T, Summable fun n ↦ a₂ n * t ^ n)
    (hs₃ : ∀ t ∈ T, Summable fun n ↦ a₃ n * t ^ n)
    (hode : ∀ t ∈ T,
      HasDerivAt (fun τ ↦ ∑' n, a₀ n * τ ^ n)
        (-(∑' n, a₀ n * t ^ n) * (∑' n, a₂ n * t ^ n) - tauBar * (∑' n, a₀ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, a₁ n * τ ^ n)
        (fBar * tauBar - (∑' n, a₁ n * t ^ n) * (∑' n, a₂ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, a₂ n * τ ^ n)
        (-fBar * (∑' n, a₁ n * t ^ n) - (∑' n, a₂ n * t ^ n) ^ 2 - fBar ^ 2 -
          tauBar * (∑' n, a₂ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, a₃ n * τ ^ n)
        (-(∑' n, a₃ n * t ^ n) * (∑' n, a₂ n * t ^ n) + tauBar * (∑' n, a₃ n * t ^ n)) t) :
    IsTanUODECoeffRec fBar tauBar a₀ a₁ a₂ a₃ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hTo 0 hT0
  have hsub : ∀ {t : ℝ}, t ∈ Set.Ioo (-r) r → t ∈ T := fun ht ↦
    hball (Metric.mem_ball.mpr (by simpa [Real.dist_eq, sub_zero] using abs_lt.mpr ht))
  rw [isTanUODECoeffRec_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine eq_of_tsum_pow_eq hr
      (fun t ht ↦ (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₀ t (hsub ht)).1)
      (fun t ht ↦ (tan_u_rhs₀_tsum hTo hT0 hs₀ hs₂ (hsub ht)).1)
      (fun t ht ↦ ?_)
    have h1 := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₀ t (hsub ht)).2.unique
      (hode t (hsub ht)).1
    exact h1.trans (tan_u_rhs₀_tsum hTo hT0 hs₀ hs₂ (hsub ht)).2.symm
  · refine eq_of_tsum_pow_eq hr
      (fun t ht ↦ (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₁ t (hsub ht)).1)
      (fun t ht ↦ (tan_u_rhs₁_tsum hTo hT0 hs₁ hs₂ (hsub ht)).1)
      (fun t ht ↦ ?_)
    have h1 := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₁ t (hsub ht)).2.unique
      (hode t (hsub ht)).2.1
    exact h1.trans (tan_u_rhs₁_tsum hTo hT0 hs₁ hs₂ (hsub ht)).2.symm
  · refine eq_of_tsum_pow_eq hr
      (fun t ht ↦ (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₂ t (hsub ht)).1)
      (fun t ht ↦ (tan_u_rhs₂_tsum hTo hT0 hs₁ hs₂ (hsub ht)).1)
      (fun t ht ↦ ?_)
    have h1 := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₂ t (hsub ht)).2.unique
      (hode t (hsub ht)).2.2.1
    exact h1.trans (tan_u_rhs₂_tsum hTo hT0 hs₁ hs₂ (hsub ht)).2.symm
  · refine eq_of_tsum_pow_eq hr
      (fun t ht ↦ (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₃ t (hsub ht)).1)
      (fun t ht ↦ (tan_u_rhs₃_tsum hTo hT0 hs₂ hs₃ (hsub ht)).1)
      (fun t ht ↦ ?_)
    have h1 := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₃ t (hsub ht)).2.unique
      (hode t (hsub ht)).2.2.2
    exact h1.trans (tan_u_rhs₃_tsum hTo hT0 hs₂ hs₃ (hsub ht)).2.symm

/-- Termwise differentiation shows that convergent power series with coefficients satisfying
`IsTanUODECoeffRec` solve `eq:ODE_tan_u` on the open convergence domain `T`. -/
theorem hasDerivAt_tsum_of_isTanUODECoeffRec {fBar tauBar : ℝ} {T : Set ℝ}
    (hTo : IsOpen T) (hT0 : (0 : ℝ) ∈ T) {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hrec : IsTanUODECoeffRec fBar tauBar a₀ a₁ a₂ a₃)
    (hs₀ : ∀ t ∈ T, Summable fun n ↦ a₀ n * t ^ n)
    (hs₁ : ∀ t ∈ T, Summable fun n ↦ a₁ n * t ^ n)
    (hs₂ : ∀ t ∈ T, Summable fun n ↦ a₂ n * t ^ n)
    (hs₃ : ∀ t ∈ T, Summable fun n ↦ a₃ n * t ^ n) :
    ∀ t ∈ T,
      HasDerivAt (fun τ ↦ ∑' n, a₀ n * τ ^ n)
        (-(∑' n, a₀ n * t ^ n) * (∑' n, a₂ n * t ^ n) - tauBar * (∑' n, a₀ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, a₁ n * τ ^ n)
        (fBar * tauBar - (∑' n, a₁ n * t ^ n) * (∑' n, a₂ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, a₂ n * τ ^ n)
        (-fBar * (∑' n, a₁ n * t ^ n) - (∑' n, a₂ n * t ^ n) ^ 2 - fBar ^ 2 -
          tauBar * (∑' n, a₂ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, a₃ n * τ ^ n)
        (-(∑' n, a₃ n * t ^ n) * (∑' n, a₂ n * t ^ n) + tauBar * (∑' n, a₃ n * t ^ n)) t := by
  rw [isTanUODECoeffRec_iff] at hrec
  rcases hrec with ⟨hr₀, hr₁, hr₂, hr₃⟩
  intro t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₀ t ht).2
    simp_rw [hr₀] at hd
    exact hd.congr_deriv (tan_u_rhs₀_tsum hTo hT0 hs₀ hs₂ ht).2
  · have hd := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₁ t ht).2
    simp_rw [hr₁] at hd
    exact hd.congr_deriv (tan_u_rhs₁_tsum hTo hT0 hs₁ hs₂ ht).2
  · have hd := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₂ t ht).2
    simp_rw [hr₂] at hd
    exact hd.congr_deriv (tan_u_rhs₂_tsum hTo hT0 hs₁ hs₂ ht).2
  · have hd := (hasDerivAt_tsum_pow_of_isOpen hTo hT0 hs₃ t ht).2
    simp_rw [hr₃] at hd
    exact hd.congr_deriv (tan_u_rhs₃_tsum hTo hT0 hs₂ hs₃ ht).2

private def tanUVecField (fBar tauBar : ℝ) (z : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then -z 0 * z 2 - tauBar * z 0
  else if i = 1 then fBar * tauBar - z 1 * z 2
  else if i = 2 then -fBar * z 1 - z 2 ^ 2 - fBar ^ 2 - tauBar * z 2
  else -z 3 * z 2 + tauBar * z 3

private lemma analyticAt_tanUVecField (fBar tauBar : ℝ) (z₀ : Fin 4 → ℝ) :
    AnalyticAt ℝ (tanUVecField fBar tauBar) z₀ := by
  have hcoord : ∀ i : Fin 4, AnalyticAt ℝ (fun z : Fin 4 → ℝ ↦ z i) z₀ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt z₀
  refine AnalyticAt.pi fun i ↦ ?_
  rcases i with ⟨_ | _ | _ | _ | k, hk⟩
  · change AnalyticAt ℝ (fun z : Fin 4 → ℝ ↦ -z 0 * z 2 - tauBar * z 0) z₀
    exact ((hcoord 0).neg.mul (hcoord 2)).sub (analyticAt_const.mul (hcoord 0))
  · change AnalyticAt ℝ (fun z : Fin 4 → ℝ ↦ fBar * tauBar - z 1 * z 2) z₀
    exact analyticAt_const.sub ((hcoord 1).mul (hcoord 2))
  · change AnalyticAt ℝ
      (fun z : Fin 4 → ℝ ↦ -fBar * z 1 - z 2 ^ 2 - fBar ^ 2 - tauBar * z 2) z₀
    exact (((analyticAt_const.mul (hcoord 1)).sub ((hcoord 2).pow 2)).sub
      analyticAt_const).sub (analyticAt_const.mul (hcoord 2))
  · change AnalyticAt ℝ (fun z : Fin 4 → ℝ ↦ -z 3 * z 2 + tauBar * z 3) z₀
    exact ((hcoord 3).neg.mul (hcoord 2)).add (analyticAt_const.mul (hcoord 3))
  · omega

/-- Local positive radius of convergence for any coefficient sequences satisfying
`IsTanUODECoeffRec`, obtained via local real-analytic Cauchy existence on `Fin 4 → ℝ`. -/
theorem exists_summable_of_isTanUODECoeffRec {fBar tauBar : ℝ} {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hrec : IsTanUODECoeffRec fBar tauBar a₀ a₁ a₂ a₃) :
    ∃ r > 0, ∀ t ∈ Set.Ioo (-r) r,
      Summable (fun n ↦ a₀ n * t ^ n) ∧
      Summable (fun n ↦ a₁ n * t ^ n) ∧
      Summable (fun n ↦ a₂ n * t ^ n) ∧
      Summable (fun n ↦ a₃ n * t ^ n) := by
  let z₀ : Fin 4 → ℝ := fun i ↦
    if i = 0 then a₀ 0 else if i = 1 then a₁ 0 else if i = 2 then a₂ 0 else a₃ 0
  obtain ⟨δ, hδ, Z, hZ0, hZ_an, hZ_ode⟩ :=
    ODE.exists_analyticAt_autonomous_ode_cauchy (t₀ := (0 : ℝ))
      (analyticAt_tanUVecField fBar tauBar z₀)
  have hZ0_an : AnalyticAt ℝ Z 0 := hZ_an 0 ⟨by linarith, by linarith⟩
  have hZi_an : ∀ i : Fin 4, AnalyticAt ℝ (fun t ↦ Z t i) 0 := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).analyticAt (Z 0)).comp
      hZ0_an
  obtain ⟨r₀, hr₀, b₀, hb₀⟩ := exists_hasSum_pow_of_analyticAt (hZi_an 0)
  obtain ⟨r₁, hr₁, b₁, hb₁⟩ := exists_hasSum_pow_of_analyticAt (hZi_an 1)
  obtain ⟨r₂, hr₂, b₂, hb₂⟩ := exists_hasSum_pow_of_analyticAt (hZi_an 2)
  obtain ⟨r₃, hr₃, b₃, hb₃⟩ := exists_hasSum_pow_of_analyticAt (hZi_an 3)
  let r : ℝ := min δ (min r₀ (min r₁ (min r₂ r₃)))
  have hr : 0 < r := lt_min hδ (lt_min hr₀ (lt_min hr₁ (lt_min hr₂ hr₃)))
  have hr_δ : r ≤ δ := min_le_left _ _
  have hr_0 : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_1 : r ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_2 : r ≤ r₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hr_3 : r ≤ r₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hmem_sub : ∀ {ρ : ℝ}, r ≤ ρ → ∀ {t : ℝ}, t ∈ Set.Ioo (-r) r → t ∈ Set.Ioo (-ρ) ρ :=
    fun hle t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hode_b : ∀ t ∈ Set.Ioo (-r) r,
      HasDerivAt (fun τ ↦ ∑' n, b₀ n * τ ^ n)
        (-(∑' n, b₀ n * t ^ n) * (∑' n, b₂ n * t ^ n) - tauBar * (∑' n, b₀ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, b₁ n * τ ^ n)
        (fBar * tauBar - (∑' n, b₁ n * t ^ n) * (∑' n, b₂ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, b₂ n * τ ^ n)
        (-fBar * (∑' n, b₁ n * t ^ n) - (∑' n, b₂ n * t ^ n) ^ 2 - fBar ^ 2 -
          tauBar * (∑' n, b₂ n * t ^ n)) t ∧
      HasDerivAt (fun τ ↦ ∑' n, b₃ n * τ ^ n)
        (-(∑' n, b₃ n * t ^ n) * (∑' n, b₂ n * t ^ n) + tauBar * (∑' n, b₃ n * t ^ n)) t := by
    intro t ht
    have ht_δ : t ∈ Set.Ioo (0 - δ) (0 + δ) := ⟨by linarith [ht.1, hr_δ], by linarith [ht.2, hr_δ]⟩
    have hdZ := hZ_ode t ht_δ
    have hd_coord : ∀ i : Fin 4,
        HasDerivAt (fun τ ↦ Z τ i) (tanUVecField fBar tauBar (Z t) i) t := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t hdZ
    have htsum_eq : ∀ (ρ : ℝ) (b : ℕ → ℝ) (i : Fin 4),
        (∀ τ ∈ Set.Ioo (-ρ) ρ, HasSum (fun n ↦ b n * τ ^ n) (Z τ i)) →
        r ≤ ρ →
        (∑' n, b n * t ^ n) = Z t i ∧
          HasDerivAt (fun τ ↦ ∑' n, b n * τ ^ n) (tanUVecField fBar tauBar (Z t) i) t := by
      intro ρ b i hb hle
      have ht_ρ : t ∈ Set.Ioo (-ρ) ρ := hmem_sub hle ht
      have hev : (fun τ ↦ ∑' n, b n * τ ^ n) =ᶠ[𝓝 t] fun τ ↦ Z τ i :=
        Filter.mem_of_superset (Ioo_mem_nhds ht_ρ.1 ht_ρ.2) fun τ hτ ↦ (hb τ hτ).tsum_eq
      exact ⟨(hb t ht_ρ).tsum_eq, (hd_coord i).congr_of_eventuallyEq hev⟩
    obtain ⟨heq₀, hd₀⟩ := htsum_eq r₀ b₀ 0 hb₀ hr_0
    obtain ⟨heq₁, hd₁⟩ := htsum_eq r₁ b₁ 1 hb₁ hr_1
    obtain ⟨heq₂, hd₂⟩ := htsum_eq r₂ b₂ 2 hb₂ hr_2
    obtain ⟨heq₃, hd₃⟩ := htsum_eq r₃ b₃ 3 hb₃ hr_3
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hd₀.congr_deriv (by
        change -Z t 0 * Z t 2 - tauBar * Z t 0 = _
        rw [heq₀, heq₂])
    · exact hd₁.congr_deriv (by
        change fBar * tauBar - Z t 1 * Z t 2 = _
        rw [heq₁, heq₂])
    · exact hd₂.congr_deriv (by
        change -fBar * Z t 1 - Z t 2 ^ 2 - fBar ^ 2 - tauBar * Z t 2 = _
        rw [heq₁, heq₂])
    · exact hd₃.congr_deriv (by
        change -Z t 3 * Z t 2 + tauBar * Z t 3 = _
        rw [heq₃, heq₂])
  have hb_rec : IsTanUODECoeffRec fBar tauBar b₀ b₁ b₂ b₃ :=
    isTanUODECoeffRec_of_hasDerivAt_tsum isOpen_Ioo ⟨by linarith, hr⟩
      (fun t ht ↦ (hb₀ t (hmem_sub hr_0 ht)).summable)
      (fun t ht ↦ (hb₁ t (hmem_sub hr_1 ht)).summable)
      (fun t ht ↦ (hb₂ t (hmem_sub hr_2 ht)).summable)
      (fun t ht ↦ (hb₃ t (hmem_sub hr_3 ht)).summable)
      hode_b
  have h_at0 : ∀ {ρ : ℝ} (hρ : 0 < ρ) {b : ℕ → ℝ} {i : Fin 4},
      (∀ t ∈ Set.Ioo (-ρ) ρ, HasSum (fun n ↦ b n * t ^ n) (Z t i)) →
      b 0 = Z 0 i := by
    intro ρ hρ b i hb
    have hsum0 := (hb 0 ⟨by linarith, hρ⟩).tsum_eq
    have hsingle : (∑' n : ℕ, b n * (0 : ℝ) ^ n) = b 0 := by
      rw [tsum_eq_single 0 (fun n hn ↦ by simp only [ne_eq, hn, not_false_eq_true, zero_pow,
        mul_zero])]
      simp only [pow_zero, mul_one]
    exact hsingle.symm.trans hsum0
  have h0 : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0 ∧ a₂ 0 = b₂ 0 ∧ a₃ 0 = b₃ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h_at0 hr₀ hb₀, hZ0]; rfl
    · rw [h_at0 hr₁ hb₁, hZ0]; rfl
    · rw [h_at0 hr₂ hb₂, hZ0]; rfl
    · rw [h_at0 hr₃ hb₃, hZ0]; rfl
  have hab := eq_of_isTanUODECoeffRec hrec hb_rec h0
  refine ⟨r, hr, fun t ht ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hb₀ t (hmem_sub hr_0 ht)).summable.congr fun n ↦ by rw [(hab n).1]
  · exact (hb₁ t (hmem_sub hr_1 ht)).summable.congr fun n ↦ by rw [(hab n).2.1]
  · exact (hb₂ t (hmem_sub hr_2 ht)).summable.congr fun n ↦ by rw [(hab n).2.2.1]
  · exact (hb₃ t (hmem_sub hr_3 ht)).summable.congr fun n ↦ by rw [(hab n).2.2.2]

end Papers.arxiv_2304_14584
