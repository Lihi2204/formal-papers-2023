module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakikat Singh, "Adaptive Search
   Optimization: Dynamic Algorithm Selection and Caching for Enhanced Database Performance",
   arXiv:2311.07826, https://arxiv.org/abs/2311.07826, DOI:
   https://doi.org/10.13140/RG.2.2.34751.69281. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_07826.InterpolationSearch
public import Papers.arxiv_2311_07826.OrderStatistics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential Function, Small-Potential Bounds, and Moment Contraction for Interpolation Search

This module collects the analytic and deterministic ingredients feeding the strong-induction proof
of `T(n) = O(log log n)` for interpolation search on uniformly distributed sorted arrays in
`Papers.arxiv_2311_07826.UniformInterpolation` (Section 4, Item 1 of `arXiv:2311.07826`,
`paper.md:279-281`, citing Perl, Itai, and Avni 1978).

## Main definitions

* `Papers.arxiv_2311_07826.potentialPhi`: concave double-logarithmic potential
  `Φ(u) = 4 ln(ln(u + 8)) + 501`.
* `Papers.arxiv_2311_07826.StrictlySortedOn`, `countLt`, `countGt`: strict-monotonicity and
  subinterval rank counts for deterministic small-potential probe bounds.
* `Papers.arxiv_2311_07826.sentineledSteps`, `expectedSentineledSteps`, `rankPotential`:
  sentineled interpolation search probe count, uniform average, and effective rank potential
  `μ(n, M, x) = n * min(x / (M + 1), 1 - x / (M + 1))`.

## Main results

* `potentialPhi_monotoneOn`, `potentialPhi_concaveOn`, `potentialPhi_ge_linear`,
  `potentialPhi_step`: monotonicity, concavity, linear base-case dominance on `[0, 248]`, and
  one-step contraction `1 + Φ(1 + √(u + 2)) ≤ Φ(u)` for `u > 248`.
* `interpolationSearchLoop_steps_le_countLt`, `interpolationSearchLoop_steps_le_countGt`:
  deterministic left- and right-side small-potential probe bounds on `interpolationSearchLoop`.
* `expectedSentineledSteps_le_linear`: `expectedSentineledSteps n M x ≤ 2 * rankPotential n M x
  + 5`.
* `expected_scaled_deviation_le`: Cauchy–Schwarz + exact order-statistic variance bound
  `E[((n + 1) / (M + 1)) * |Y_k - x|] ≤ 1 + √(rankPotential n M x + 2)`.
-/

public section

namespace Papers.arxiv_2311_07826

open Finset

/-! ### Concave potential `Φ(u) = 4 ln(ln(u + 8)) + 501` -/

/-- Concave double-logarithmic potential bounding expected interpolation search probes. -/
@[expose] noncomputable def potentialPhi (u : ℝ) : ℝ :=
  4 * Real.log (Real.log (u + 8)) + 501

private theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private theorem two_lt_log_add_eight {u : ℝ} (hu : 0 ≤ u) : 2 < Real.log (u + 8) := by
  have h1 : Real.exp 2 < u + 8 := lt_of_lt_of_le exp_two_lt_eight (by linarith)
  have h2 := Real.log_lt_log (Real.exp_pos 2) h1
  rwa [Real.log_exp] at h2

private theorem log_log_add_eight_pos {u : ℝ} (hu : 0 ≤ u) :
    0 < Real.log (Real.log (u + 8)) :=
  Real.log_pos (lt_trans (by norm_num) (two_lt_log_add_eight hu))

/-- `potentialPhi u ≥ 501` for all `u ≥ 0`. -/
theorem five_hundred_one_le_potentialPhi {u : ℝ} (hu : 0 ≤ u) :
    501 ≤ potentialPhi u := by
  unfold potentialPhi
  linarith [log_log_add_eight_pos hu]

/-- `potentialPhi` is monotone increasing on `[0, ∞)`. -/
theorem potentialPhi_monotoneOn : MonotoneOn potentialPhi (Set.Ici 0) := by
  intro a ha b hb hab
  unfold potentialPhi
  have ha2 : 0 < Real.log (a + 8) := lt_trans (by norm_num) (two_lt_log_add_eight ha)
  have h1 : Real.log (a + 8) ≤ Real.log (b + 8) :=
    Real.log_le_log (by linarith [Set.mem_Ici.mp ha]) (by linarith)
  have h2 : Real.log (Real.log (a + 8)) ≤ Real.log (Real.log (b + 8)) :=
    Real.log_le_log ha2 h1
  linarith

/-- `potentialPhi` is concave on `[0, ∞)`. -/
theorem potentialPhi_concaveOn : ConcaveOn ℝ (Set.Ici 0) potentialPhi := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  have hgx_pos : 0 < Real.log (x + 8) := lt_trans (by norm_num) (two_lt_log_add_eight hx0)
  have hgy_pos : 0 < Real.log (y + 8) := lt_trans (by norm_num) (two_lt_log_add_eight hy0)
  have hcomb_eq : a * (x + 8) + b * (y + 8) = (a * x + b * y) + 8 := by
    calc
      a * (x + 8) + b * (y + 8) = a * x + b * y + (a + b) * 8 := by ring
      _ = (a * x + b * y) + 8 := by rw [hab, one_mul]
  have hlog1 : a * Real.log (x + 8) + b * Real.log (y + 8) ≤ Real.log ((a * x + b * y) + 8) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show x + 8 ∈ Set.Ioi 0 by simp; linarith)
      (show y + 8 ∈ Set.Ioi 0 by simp; linarith) ha hb hab
    simpa [smul_eq_mul, hcomb_eq] using h
  have hlog_comb_pos : 0 < a * Real.log (x + 8) + b * Real.log (y + 8) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hgy_pos
    · have h1 : 0 < a * Real.log (x + 8) := mul_pos ha' hgx_pos
      have h2 : 0 ≤ b * Real.log (y + 8) := mul_nonneg hb hgy_pos.le
      linarith
  have hlog2 : a * Real.log (Real.log (x + 8)) + b * Real.log (Real.log (y + 8)) ≤
      Real.log (a * Real.log (x + 8) + b * Real.log (y + 8)) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show Real.log (x + 8) ∈ Set.Ioi 0 from hgx_pos)
      (show Real.log (y + 8) ∈ Set.Ioi 0 from hgy_pos) ha hb hab
    simpa [smul_eq_mul] using h
  have hlog3 : Real.log (a * Real.log (x + 8) + b * Real.log (y + 8)) ≤
      Real.log (Real.log ((a * x + b * y) + 8)) :=
    Real.log_le_log hlog_comb_pos hlog1
  simp only [potentialPhi, smul_eq_mul]
  have hlin : a * (4 * Real.log (Real.log (x + 8)) + 501) +
      b * (4 * Real.log (Real.log (y + 8)) + 501) =
      4 * (a * Real.log (Real.log (x + 8)) + b * Real.log (Real.log (y + 8))) +
        (a + b) * 501 := by ring
  rw [hlin, hab, one_mul]
  linarith

/-- Base-case dominance: `2 * u + 5 ≤ potentialPhi u` for all `0 ≤ u ≤ 248`. -/
theorem potentialPhi_ge_linear {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 248) :
    2 * u + 5 ≤ potentialPhi u := by
  unfold potentialPhi
  have hpos := log_log_add_eight_pos hu0
  linarith

/-- One-step contraction: for all `u > 248`, `1 + potentialPhi (1 + √(u + 2)) ≤ potentialPhi u`. -/
theorem potentialPhi_step {u : ℝ} (hu : 248 < u) :
    1 + potentialPhi (1 + Real.sqrt (u + 2)) ≤ potentialPhi u := by
  set s : ℝ := Real.sqrt (Real.sqrt (u + 8))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.sqrt (u + 8) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = u + 8 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (u + 8)) ^ 2 := by rw [hs2]
      _ = u + 8 := Real.sq_sqrt (by linarith)
  have hs4_ge : (4 : ℝ) ≤ s := by
    by_contra hlt
    push Not at hlt
    have hpow : s ^ 4 < (4 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hs_nn (by decide)
    linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
  have hsq_le : Real.sqrt (u + 2) ≤ s ^ 2 := by
    rw [hs2]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpoly : 1 + Real.sqrt (u + 2) + 8 ≤ s ^ 3 := by
    have h1 : 9 + s ^ 2 ≤ s ^ 3 := by nlinarith
    linarith
  have hpos_lhs : 0 < 1 + Real.sqrt (u + 2) + 8 := by positivity
  have hpow4 : (1 + Real.sqrt (u + 2) + 8) ^ 4 ≤ (u + 8) ^ 3 := by
    calc
      (1 + Real.sqrt (u + 2) + 8) ^ 4 ≤ (s ^ 3) ^ 4 :=
        pow_le_pow_left₀ hpos_lhs.le hpoly 4
      _ = (s ^ 4) ^ 3 := by ring
      _ = (u + 8) ^ 3 := by rw [hs4]
  have hlog_pow : 4 * Real.log (1 + Real.sqrt (u + 2) + 8) ≤ 3 * Real.log (u + 8) := by
    have h := Real.log_le_log (by positivity) hpow4
    simpa [Real.log_pow] using h
  have hlog_ratio : Real.log (1 + Real.sqrt (u + 2) + 8) ≤ (3 / 4 : ℝ) * Real.log (u + 8) := by
    linarith
  have hlog_lhs_pos : 0 < Real.log (1 + Real.sqrt (u + 2) + 8) :=
    lt_trans (by norm_num) (two_lt_log_add_eight (by positivity))
  have hlog_u_pos : 0 < Real.log (u + 8) :=
    lt_trans (by norm_num) (two_lt_log_add_eight (by linarith))
  have hlog2 : Real.log (Real.log (1 + Real.sqrt (u + 2) + 8)) ≤
      Real.log (3 / 4 : ℝ) + Real.log (Real.log (u + 8)) := by
    calc
      Real.log (Real.log (1 + Real.sqrt (u + 2) + 8))
          ≤ Real.log ((3 / 4 : ℝ) * Real.log (u + 8)) :=
            Real.log_le_log hlog_lhs_pos hlog_ratio
      _ = Real.log (3 / 4 : ℝ) + Real.log (Real.log (u + 8)) :=
            Real.log_mul (by norm_num) hlog_u_pos.ne'
  have hlog34 : 4 * Real.log (3 / 4 : ℝ) ≤ -1 := by
    have h1 : Real.exp 1 < (4 / 3 : ℝ) ^ 4 := by
      have hexp : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith [show (4 / 3 : ℝ) ^ 4 = 256 / 81 by norm_num]
    have h2 : 1 < 4 * Real.log (4 / 3 : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos 1) h1
      rw [Real.log_exp, Real.log_pow] at h
      simpa using h
    have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  unfold potentialPhi
  linarith

/-! ### Deterministic small-potential probe bounds on `interpolationSearchLoop` -/

/-- Strict monotonicity of `arr` on the closed index interval `[left, right]`. -/
@[expose] def StrictlySortedOn (arr : Array ℤ) (left right : ℕ) : Prop :=
  ∀ (i j : ℕ) (hi : i < arr.size) (hj : j < arr.size),
    left ≤ i → i < j → j ≤ right → arr[i] < arr[j]

/-- Count of indices `i ∈ [left, right]` with `arr[i] < target`. -/
@[expose] def countLt (arr : Array ℤ) (left right : ℕ) (target : ℤ) : ℕ :=
  ((Finset.Icc left right).filter fun i ↦ if h : i < arr.size then arr[i] < target else false).card

/-- Count of indices `i ∈ [left, right]` with `target < arr[i]`. -/
@[expose] def countGt (arr : Array ℤ) (left right : ℕ) (target : ℤ) : ℕ :=
  ((Finset.Icc left right).filter fun i ↦ if h : i < arr.size then target < arr[i] else false).card

private theorem probe_offset_mono_left {a a' t b : ℤ} {d d' : ℕ}
    (haa' : a ≤ a') (ha't : a' ≤ t) (htb : t ≤ b) (ha'b : a' < b) (hdd' : d' ≤ d) :
    ((t - a').toNat * d') / (b - a').toNat ≤ ((t - a).toNat * d) / (b - a).toNat := by
  have hv' : 0 < (b - a').toNat := by omega
  have hv : 0 < (b - a).toNat := by omega
  rw [Nat.le_div_iff_mul_le hv]
  set q := ((t - a').toNat * d') / (b - a').toNat
  have hq : q * (b - a').toNat ≤ (t - a').toNat * d' := Nat.div_mul_le_self _ _
  have hcross : (t - a').toNat * (b - a).toNat ≤ (t - a).toNat * (b - a').toNat := by
    have h1 : (((t - a').toNat * (b - a).toNat : ℕ) : ℤ) ≤
        (((t - a).toNat * (b - a').toNat : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ t - a'),
        Int.toNat_of_nonneg (by omega : 0 ≤ b - a),
        Int.toNat_of_nonneg (by omega : 0 ≤ t - a),
        Int.toNat_of_nonneg (by omega : 0 ≤ b - a')]
      nlinarith
    exact Int.ofNat_le.mp h1
  have hmul : q * (b - a).toNat * (b - a').toNat ≤ (t - a).toNat * d * (b - a').toNat := by
    calc
      q * (b - a).toNat * (b - a').toNat
          = (q * (b - a').toNat) * (b - a).toNat := by ring
      _ ≤ ((t - a').toNat * d') * (b - a).toNat := Nat.mul_le_mul_right _ hq
      _ = ((t - a').toNat * (b - a).toNat) * d' := by ring
      _ ≤ ((t - a).toNat * (b - a').toNat) * d := Nat.mul_le_mul hcross hdd'
      _ = (t - a).toNat * d * (b - a').toNat := by ring
  exact Nat.le_of_mul_le_mul_right hmul hv'

private theorem probe_rem_mono_right {a t b' b : ℤ} {d d' : ℕ}
    (htb' : t ≤ b') (hb'b : b' ≤ b) (hab' : a < b') (hdd' : d' ≤ d) :
    d' - ((t - a).toNat * d') / (b' - a).toNat ≤ d - ((t - a).toNat * d) / (b - a).toNat := by
  set u := (t - a).toNat
  set v' := (b' - a).toNat
  set v := (b - a).toNat
  have hv' : 0 < v' := by omega
  have hv : 0 < v := by omega
  have huv' : u ≤ v' := by omega
  have hv'v : v' ≤ v := by omega
  set r' := d' - (u * d') / v'
  set r := d - (u * d) / v
  by_cases hr'0 : r' = 0
  · rw [hr'0]; exact Nat.zero_le _
  · have hq'_le : (u * d') / v' ≤ d' := by
      rw [Nat.div_le_iff_le_mul_add_pred hv']
      have : u * d' ≤ v' * d' := Nat.mul_le_mul_right d' huv'
      nlinarith
    have hq_le : (u * d) / v ≤ d := by
      rw [Nat.div_le_iff_le_mul_add_pred hv]
      have : u * d ≤ v * d := Nat.mul_le_mul_right d (le_trans huv' hv'v)
      nlinarith
    have h1 : (r' - 1) * v' < (v' - u) * d' := by
      have hdiv_gt : u * d' < ((u * d') / v' + 1) * v' := by
        simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (u * d') hv'
      have hsub1 : (r' - 1) + ((u * d') / v' + 1) = d' := by omega
      have hmul1 : (r' - 1) * v' + ((u * d') / v' + 1) * v' = d' * v' := by
        rw [← Nat.add_mul, hsub1]
      have hmul2 : (v' - u) * d' + u * d' = d' * v' := by
        rw [← Nat.add_mul, Nat.sub_add_cancel huv', Nat.mul_comm]
      omega
    have h2 : (v - u) * d ≤ r * v := by
      have hdiv_le : (u * d) / v * v ≤ u * d := Nat.div_mul_le_self _ _
      have hsub2 : r + (u * d) / v = d := by omega
      have hmul1 : r * v + (u * d) / v * v = d * v := by
        rw [← Nat.add_mul, hsub2]
      have hmul2 : (v - u) * d + u * d = d * v := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_trans huv' hv'v), Nat.mul_comm]
      omega
    have hcross : (v' - u) * v ≤ (v - u) * v' := by
      have hz : (((v' - u) * v : ℕ) : ℤ) ≤ (((v - u) * v' : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub huv', Nat.cast_sub (le_trans huv' hv'v)]
        have h1' : (v' : ℤ) ≤ (v : ℤ) := Int.ofNat_le.mpr hv'v
        have h2' : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
        nlinarith
      exact Int.ofNat_le.mp hz
    have hlt_mul : (r' - 1) * (v' * v) < r * (v' * v) := by
      calc
        (r' - 1) * (v' * v) = ((r' - 1) * v') * v := by ring
        _ < ((v' - u) * d') * v := Nat.mul_lt_mul_of_pos_right h1 hv
        _ = ((v' - u) * v) * d' := by ring
        _ ≤ ((v - u) * v') * d := Nat.mul_le_mul hcross hdd'
        _ = ((v - u) * d) * v' := by ring
        _ ≤ (r * v) * v' := Nat.mul_le_mul_right v' h2
        _ = r * (v' * v) := by ring
    have hlt : r' - 1 < r := Nat.lt_of_mul_lt_mul_right hlt_mul
    omega

private theorem countLt_strict_drop {arr : Array ℤ} {left pos right : ℕ} {target : ℤ}
    (hpos_lt : pos < arr.size) (hlp : left ≤ pos) (hpr : pos ≤ right)
    (hv : arr[pos]'hpos_lt < target) :
    countLt arr (pos + 1) right target + 1 ≤ countLt arr left right target := by
  unfold countLt
  have hsub : (Finset.Icc (pos + 1) right).filter
        (fun i ↦ if h : i < arr.size then arr[i] < target else false) ⊆
      ((Finset.Icc left right).filter
        (fun i ↦ if h : i < arr.size then arr[i] < target else false)).erase pos := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨by omega, ⟨by omega, hi.1.2⟩, hi.2⟩
  have hmem : pos ∈ (Finset.Icc left right).filter
      (fun i ↦ if h : i < arr.size then arr[i] < target else false) := by
    simp [Finset.mem_filter, Finset.mem_Icc, hlp, hpr, hpos_lt, hv]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  have hpos_card := Finset.card_pos.mpr ⟨pos, hmem⟩
  omega

private theorem countGt_strict_drop {arr : Array ℤ} {left pos right : ℕ} {target : ℤ}
    (hpos_lt : pos < arr.size) (hlp : left < pos) (hpr : pos ≤ right)
    (hv : target < arr[pos]'hpos_lt) :
    countGt arr left (pos - 1) target + 1 ≤ countGt arr left right target := by
  unfold countGt
  have hsub : (Finset.Icc left (pos - 1)).filter
        (fun i ↦ if h : i < arr.size then target < arr[i] else false) ⊆
      ((Finset.Icc left right).filter
        (fun i ↦ if h : i < arr.size then target < arr[i] else false)).erase pos := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨by omega, ⟨hi.1.1, by omega⟩, hi.2⟩
  have hmem : pos ∈ (Finset.Icc left right).filter
      (fun i ↦ if h : i < arr.size then target < arr[i] else false) := by
    simp [Finset.mem_filter, Finset.mem_Icc, le_of_lt hlp, hpr, hpos_lt, hv]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  have hpos_card := Finset.card_pos.mpr ⟨pos, hmem⟩
  omega

/-- Deterministic left-side small-potential probe bound on `interpolationSearchLoop`. -/
theorem interpolationSearchLoop_steps_le_countLt {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hr : right < arr.size) (hlr : left ≤ right)
    (hstrict : StrictlySortedOn arr left right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hr)
    (hlt : arr[left]'(by omega) < arr[right]'hr) :
    (interpolationSearchLoop arr target left right hr).2 ≤
      countLt arr left right target +
        (interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hr) target - left) +
        1 := by
  fun_induction interpolationSearchLoop arr target left right hr with
  | case1 => omega
  | case2 left right hr hlr' hrange' hlt' pos hpos_bounds v hne hvlt res ih =>
    dsimp only [res]
    have hdrop := countLt_strict_drop (arr := arr) (left := left) (pos := pos) (right := right)
      (target := target) (by omega) hpos_bounds.1 hpos_bounds.2 hvlt
    by_cases hnext_lr : pos + 1 ≤ right
    · by_cases hnext_r : arr[pos + 1]'(by omega) ≤ target ∧ target ≤ arr[right]'hr
      · by_cases hnext_lt : arr[pos + 1]'(by omega) < arr[right]'hr
        · have hstrict' : StrictlySortedOn arr (pos + 1) right :=
            fun i j hi hj h1 h2 h3 ↦ hstrict i j hi hj (by omega) h2 h3
          have hih := ih hnext_lr hstrict' hnext_r hnext_lt
          have hmono_q : interpolationProbe (pos + 1) right (arr[pos + 1]'(by omega))
              (arr[right]'hr) target - (pos + 1) ≤
              interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hr) target -
                left := by
            rw [interpolationProbe_sub_left, interpolationProbe_sub_left]
            have haa' : arr[left]'(by omega) ≤ arr[pos + 1]'(by omega) :=
              le_of_lt (hstrict left (pos + 1) (by omega) (by omega) le_rfl (by omega) hnext_lr)
            exact probe_offset_mono_left haa' hnext_r.1 hnext_r.2 hnext_lt (by omega)
          omega
        · rw [interpolationSearchLoop_of_eq_ends hr hnext_lr hnext_r hnext_lt]
          omega
      · rw [interpolationSearchLoop_of_not_range hr hnext_lr hnext_r]
        omega
    · rw [interpolationSearchLoop_of_gt hr hnext_lr]
      omega
  | case3 left right hr hlr' hrange' hlt' pos hpos_bounds v hne hvlt hpl res _ =>
    dsimp only [res]
    have hle := interpolationSearchLoop_steps_le arr target left (pos - 1) (by omega)
    omega
  | case4 => omega
  | case5 => omega
  | case6 => omega
  | case7 => omega

/-- Deterministic right-side small-potential probe bound on `interpolationSearchLoop`. -/
theorem interpolationSearchLoop_steps_le_countGt {arr : Array ℤ} {target : ℤ} {left right : ℕ}
    (hr : right < arr.size) (hlr : left ≤ right)
    (hstrict : StrictlySortedOn arr left right)
    (hrange : arr[left]'(by omega) ≤ target ∧ target ≤ arr[right]'hr)
    (hlt : arr[left]'(by omega) < arr[right]'hr) :
    (interpolationSearchLoop arr target left right hr).2 ≤
      countGt arr left right target +
        (right - interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hr) target) +
        1 := by
  fun_induction interpolationSearchLoop arr target left right hr with
  | case1 => omega
  | case2 left right hr hlr' hrange' hlt' pos hpos_bounds v hne hvlt res _ =>
    dsimp only [res]
    have hle := interpolationSearchLoop_steps_le arr target (pos + 1) right hr
    omega
  | case3 left right hr hlr' hrange' hlt' pos hpos_bounds v hne hvlt hpl res ih =>
    dsimp only [res]
    have hvgt : target < v := by omega
    have hdrop := countGt_strict_drop (arr := arr) (left := left) (pos := pos) (right := right)
      (target := target) (by omega) hpl hpos_bounds.2 hvgt
    have hnext_lr : left ≤ pos - 1 := by omega
    by_cases hnext_r : arr[left]'(by omega) ≤ target ∧ target ≤ arr[pos - 1]'(by omega)
    · by_cases hnext_lt : arr[left]'(by omega) < arr[pos - 1]'(by omega)
      · have hstrict' : StrictlySortedOn arr left (pos - 1) :=
          fun i j hi hj h1 h2 h3 ↦ hstrict i j hi hj h1 h2 (by omega)
        have hih := ih hnext_lr hstrict' hnext_r hnext_lt
        have hmono_q : (pos - 1) - interpolationProbe left (pos - 1) (arr[left]'(by omega))
            (arr[pos - 1]'(by omega)) target ≤
            right - interpolationProbe left right (arr[left]'(by omega)) (arr[right]'hr)
              target := by
          have hb'b : arr[pos - 1]'(by omega) ≤ arr[right]'hr :=
            le_of_lt (hstrict (pos - 1) right (by omega) hr hnext_lr (by omega) le_rfl)
          have hrem := probe_rem_mono_right hnext_r.2 hb'b hnext_lt (by omega :
            pos - 1 - left ≤ right - left)
          rw [right_sub_interpolationProbe, right_sub_interpolationProbe]
          exact hrem
        omega
      · rw [interpolationSearchLoop_of_eq_ends (by omega) hnext_lr hnext_r hnext_lt]
        omega
    · rw [interpolationSearchLoop_of_not_range (by omega) hnext_lr hnext_r]
      omega
  | case4 => omega
  | case5 => omega
  | case6 => omega
  | case7 => omega

/-! ### Sentineled interpolation search, small-potential bound, and moment bound -/

/-- Number of interpolation search probes on `sentineledArray M S` for target `x`. -/
@[expose] def sentineledSteps (M x : ℕ) (S : Finset ℕ) : ℕ :=
  interpolationSearchSteps (sentineledArray M S) (x : ℤ)

/-- Uniform expectation of `sentineledSteps M x S` over all `n`-element subsets `S ⊆ {1, ..., M}`.
-/
@[expose] noncomputable def expectedSentineledSteps (n M x : ℕ) : ℝ :=
  (∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ)) / (M.choose n : ℝ)

/-- Effective rank potential `μ(n, M, x) = n * min(x / (M + 1), 1 - x / (M + 1))`. -/
@[expose] noncomputable def rankPotential (n M x : ℕ) : ℝ :=
  (n : ℝ) * min ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) (1 - (x : ℝ) / ((M + 1 : ℕ) : ℝ))

/-- Helper lemma: equal right endpoints give equal `interpolationSearchLoop` results. -/
theorem interpolationSearchLoop_right_eq {arr : Array ℤ} {target : ℤ} {left r₁ r₂ : ℕ}
    (h : r₁ = r₂) (h₁ : r₁ < arr.size) (h₂ : r₂ < arr.size) :
    interpolationSearchLoop arr target left r₁ h₁ =
      interpolationSearchLoop arr target left r₂ h₂ := by
  subst h
  rfl

/-- `sentineledSteps M x S` equals the loop step count on `[0, n + 1]` whenever `S.card = n`. -/
theorem sentineledSteps_eq_loop {n M x : ℕ} {S : Finset ℕ} (hcard : S.card = n) :
    sentineledSteps M x S =
      (interpolationSearchLoop (sentineledArray M S) (x : ℤ) 0 (n + 1) (by simp [hcard])).2 := by
  subst hcard
  unfold sentineledSteps
  have hne : (sentineledArray M S).size ≠ 0 := by simp
  rw [interpolationSearchSteps_eq_loop hne]
  exact congrArg Prod.snd (interpolationSearchLoop_right_eq (by simp) _ _)

/-- Converting an upper bound on `expectedSentineledSteps` into a bound on the total probe sum. -/
theorem sum_sentineledSteps_le_of_expected_le {n M x : ℕ} {B : ℝ} (hnM : n ≤ M)
    (h : expectedSentineledSteps n M x ≤ B) :
    ∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ) ≤ (M.choose n : ℝ) * B := by
  have hch_pos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
  unfold expectedSentineledSteps at h
  rwa [div_le_iff₀ hch_pos, mul_comm] at h

/-- Writing `expectedSentineledSteps` via pivot decomposition at rank `k`. -/
theorem expectedSentineledSteps_eq_pivot_div {n M k x : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    expectedSentineledSteps n M x =
      (∑ y ∈ Finset.Icc 1 M,
        ∑ L ∈ uniformSubsets (k - 1) (y - 1),
          ∑ R ∈ uniformSubsets (n - k) (M - y),
            (sentineledSteps M x (pivotJoin y L R) : ℝ)) / (M.choose n : ℝ) := by
  unfold expectedSentineledSteps
  rw [sum_uniformSubsets_pivot hk1 hkn]

/-- `rankPotential n M x ≥ 0` whenever `x ≤ M`. -/
theorem rankPotential_nonneg {n M x : ℕ} (hxM : x ≤ M) :
    0 ≤ rankPotential n M x := by
  unfold rankPotential
  have h1 : (0 : ℝ) ≤ (x : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
  have h2 : (x : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show x ≤ M + 1 by omega)
  exact mul_nonneg (Nat.cast_nonneg n) (le_min h1 (by linarith))

/-- `rankPotential n M x ≤ n / 2`. -/
theorem rankPotential_le_half {n M x : ℕ} :
    rankPotential n M x ≤ (n : ℝ) / 2 := by
  unfold rankPotential
  have hmin : min ((x : ℝ) / ((M + 1 : ℕ) : ℝ)) (1 - (x : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
    by_cases h : (x : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  have h := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg n)
  linarith

private theorem sentineledArray_countLt {n M x : ℕ} {S : Finset ℕ}
    (hS : S ∈ uniformSubsets n M) (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    countLt (sentineledArray M S) 0 (n + 1) (x : ℤ) = (S.filter (· < x)).card + 1 := by
  have hS' := mem_uniformSubsets.mp hS
  unfold countLt
  let A := (Finset.Icc 0 (n + 1)).filter
    fun i ↦ if h : i < (sentineledArray M S).size then (sentineledArray M S)[i] < (x : ℤ) else false
  have h0mem : 0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_Icc, le_rfl, Nat.zero_le, and_self, true_and]
    rw [dite_eq_left (by simp [hS'.2]), sentineledArray_get_zero]
    exact Int.natCast_pos.mpr (by omega)
  have hcard_erase : A.card = (A.erase 0).card + 1 := (Finset.card_erase_add_one h0mem).symm
  rw [hcard_erase]
  congr 1
  have hnot_last : ∀ i ∈ A.erase 0, i ≠ n + 1 := by
    intro i hi hEq
    subst hEq
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    have hcond := hi.2.2
    rw [dite_eq_left (by simp [hS'.2]), sentineledArray_get_last_of_card M S hS'.2] at hcond
    omega
  refine Finset.card_bij (fun i hi ↦ S.orderEmbOfFin hS'.2 ⟨i - 1, ?_⟩) ?_ ?_ ?_
  · have hne := hnot_last i hi
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    omega
  · intro i hi
    have hne := hnot_last i hi
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    have hcond := hi.2.2
    rw [dite_eq_left (by simp [hS'.2]; omega),
      sentineledArray_get_interior M S hS'.2 (by omega) (by omega)] at hcond
    exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hS'.2 ⟨i - 1, by omega⟩,
      Int.ofNat_lt.mp hcond⟩
  · intro i₁ hi₁ i₂ hi₂ hEq
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    have := congrArg Fin.val ((S.orderEmbOfFin hS'.2).injective hEq)
    dsimp at this
    omega
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have hrange : a ∈ Set.range (S.orderEmbOfFin hS'.2) := by
      rw [Finset.range_orderEmbOfFin]; exact ha.1
    rcases hrange with ⟨j, rfl⟩
    refine ⟨j.1 + 1, ?_, ?_⟩
    · simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
      have hlt_sz : j.1 + 1 < (sentineledArray M S).size := by
        rw [sentineledArray_size, hS'.2]
        exact Nat.add_lt_add_right (lt_trans j.2 (Nat.lt_succ_self n)) 1
      rw [dite_eq_left hlt_sz,
        sentineledArray_get_interior M S hS'.2 (by omega) (by omega)]
      have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext rfl
      rw [hj]
      exact Int.ofNat_lt.mpr ha.2
    · exact congrArg (S.orderEmbOfFin hS'.2) (Fin.ext rfl)

private theorem sentineledArray_countGt {n M x : ℕ} {S : Finset ℕ}
    (hS : S ∈ uniformSubsets n M) (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    countGt (sentineledArray M S) 0 (n + 1) (x : ℤ) = (S.filter (x < ·)).card + 1 := by
  have hS' := mem_uniformSubsets.mp hS
  unfold countGt
  let A := (Finset.Icc 0 (n + 1)).filter
    fun i ↦ if h : i < (sentineledArray M S).size then (x : ℤ) < (sentineledArray M S)[i] else false
  have hlast_mem : n + 1 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, le_rfl, and_self, true_and]
    rw [dite_eq_left (by simp [hS'.2]), sentineledArray_get_last_of_card M S hS'.2]
    exact Int.ofNat_lt.mpr (by omega)
  have hcard_erase : A.card = (A.erase (n + 1)).card + 1 :=
    (Finset.card_erase_add_one hlast_mem).symm
  rw [hcard_erase]
  congr 1
  have hnot_zero : ∀ i ∈ A.erase (n + 1), i ≠ 0 := by
    intro i hi hEq
    subst hEq
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    have hcond := hi.2.2
    rw [dite_eq_left (by simp [hS'.2]), sentineledArray_get_zero] at hcond
    omega
  refine Finset.card_bij (fun i hi ↦ S.orderEmbOfFin hS'.2 ⟨i - 1, ?_⟩) ?_ ?_ ?_
  · have hne := hnot_zero i hi
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    omega
  · intro i hi
    have hne := hnot_zero i hi
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    have hcond := hi.2.2
    rw [dite_eq_left (by simp [hS'.2]; omega),
      sentineledArray_get_interior M S hS'.2 (by omega) (by omega)] at hcond
    exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem hS'.2 ⟨i - 1, by omega⟩,
      Int.ofNat_lt.mp hcond⟩
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 := hnot_zero i₁ hi₁
    have h2 := hnot_zero i₂ hi₂
    have := congrArg Fin.val ((S.orderEmbOfFin hS'.2).injective hEq)
    dsimp at this
    omega
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have hrange : a ∈ Set.range (S.orderEmbOfFin hS'.2) := by
      rw [Finset.range_orderEmbOfFin]; exact ha.1
    rcases hrange with ⟨j, rfl⟩
    refine ⟨j.1 + 1, ?_, ?_⟩
    · simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨by omega, by omega⟩, ?_⟩
      have hlt_sz : j.1 + 1 < (sentineledArray M S).size := by
        rw [sentineledArray_size, hS'.2]
        exact Nat.add_lt_add_right (lt_trans j.2 (Nat.lt_succ_self n)) 1
      rw [dite_eq_left hlt_sz,
        sentineledArray_get_interior M S hS'.2 (by omega) (by omega)]
      have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin n) = j := Fin.ext rfl
      rw [hj]
      exact Int.ofNat_lt.mpr ha.2
    · exact congrArg (S.orderEmbOfFin hS'.2) (Fin.ext rfl)

/-- Small-potential expected probe bound: `expectedSentineledSteps n M x ≤ 2 * rankPotential n M x
+ 5` for all `n ≤ M` and `1 ≤ x ≤ M`. -/
theorem expectedSentineledSteps_le_linear {n M x : ℕ} (hnM : n ≤ M) (hx1 : 1 ≤ x) (hxM : x ≤ M) :
    expectedSentineledSteps n M x ≤ 2 * rankPotential n M x + 5 := by
  have hpos : (0 : ℝ) < (M.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hnM)
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  set p : ℝ := (x : ℝ) / ((M + 1 : ℕ) : ℝ)
  have hleft_exp : expectedSentineledSteps n M x ≤ 2 * ((n : ℝ) * p) + 5 := by
    have hpt : ∀ S ∈ uniformSubsets n M,
        (sentineledSteps M x S : ℝ) ≤
          ((S.filter (· < x)).card : ℝ) + ((n + 1 : ℕ) : ℝ) * p + 2 := by
      intro S hS
      have hS' := mem_uniformSubsets.mp hS
      have hstrict : StrictlySortedOn (sentineledArray M S) 0 (n + 1) :=
        fun i j hi hj _ hij _ ↦ sentineledArray_strictMono hS'.1 hi hj hij
      have h0 : (sentineledArray M S)[0]'(by simp [hS'.2]) = 0 := sentineledArray_get_zero M S
      have hlast : (sentineledArray M S)[n + 1]'(by simp [hS'.2]) = ((M + 1 : ℕ) : ℤ) :=
        sentineledArray_get_last_of_card M S hS'.2
      have hbound := interpolationSearchLoop_steps_le_countLt (arr := sentineledArray M S)
        (target := (x : ℤ)) (left := 0) (right := n + 1) (by simp [hS'.2]) (Nat.zero_le _)
        hstrict (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega)
      rw [sentineledArray_countLt hS hx1 hxM, h0, hlast] at hbound
      have hprobe : interpolationProbe 0 (n + 1) 0 ((M + 1 : ℕ) : ℤ) (x : ℤ) - 0 =
          (x * (n + 1)) / (M + 1) := by
        rw [interpolationProbe_zero_nat, Nat.sub_zero]
      rw [hprobe, ← sentineledSteps_eq_loop hS'.2] at hbound
      have hdiv_le : (((x * (n + 1)) / (M + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p := by
        rw [show ((n + 1 : ℕ) : ℝ) * p = ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by
          simp only [p, Nat.cast_mul]; ring]
        rw [le_div_iff₀ hM1]
        exact_mod_cast Nat.div_mul_le_self (x * (n + 1)) (M + 1)
      have hcast : (sentineledSteps M x S : ℝ) ≤
          ((S.filter (· < x)).card : ℝ) + 1 + (((x * (n + 1)) / (M + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hbound
      linarith
    have hsum_le : ∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ) ≤
        (∑ S ∈ uniformSubsets n M, ((S.filter (· < x)).card : ℝ)) +
          (((n + 1 : ℕ) : ℝ) * p + 2) * (M.choose n : ℝ) := by
      calc
        ∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ)
            ≤ ∑ S ∈ uniformSubsets n M,
                (((S.filter (· < x)).card : ℝ) + (((n + 1 : ℕ) : ℝ) * p + 2)) :=
              Finset.sum_le_sum fun S hS ↦ by linarith [hpt S hS]
        _ = (∑ S ∈ uniformSubsets n M, ((S.filter (· < x)).card : ℝ)) +
              (((n + 1 : ℕ) : ℝ) * p + 2) * (M.choose n : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_uniformSubsets,
                mul_comm]
    unfold expectedSentineledSteps
    have hdiv : (∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ)) / (M.choose n : ℝ) ≤
        (∑ S ∈ uniformSubsets n M, ((S.filter (· < x)).card : ℝ)) / (M.choose n : ℝ) +
          (((n + 1 : ℕ) : ℝ) * p + 2) := by
      rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
      exact hsum_le
    rw [expected_countLt_uniformSubsets hnM hx1 hxM] at hdiv
    have hrank_le : (n : ℝ) * ((x - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (n : ℝ) * p := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      rw [show (n : ℝ) * p = (n : ℝ) * (x : ℝ) / ((M + 1 : ℕ) : ℝ) by simp only [p]; ring]
      rw [div_le_div_iff₀ hMpos hM1]
      have h1 : ((x - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ≤ (x : ℝ) * (M : ℝ) := by
        rw [Nat.cast_sub hx1]; push_cast
        have hxM' : (x : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hxM
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hp_le1 : p ≤ 1 := by
      rw [div_le_one hM1]; exact_mod_cast (show x ≤ M + 1 by omega)
    have hcast_n1 : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
    linarith
  have hright_exp : expectedSentineledSteps n M x ≤ 2 * ((n : ℝ) * (1 - p)) + 5 := by
    have hpt : ∀ S ∈ uniformSubsets n M,
        (sentineledSteps M x S : ℝ) ≤
          ((S.filter (x < ·)).card : ℝ) + ((n + 1 : ℕ) : ℝ) * (1 - p) + 3 := by
      intro S hS
      have hS' := mem_uniformSubsets.mp hS
      have hstrict : StrictlySortedOn (sentineledArray M S) 0 (n + 1) :=
        fun i j hi hj _ hij _ ↦ sentineledArray_strictMono hS'.1 hi hj hij
      have h0 : (sentineledArray M S)[0]'(by simp [hS'.2]) = 0 := sentineledArray_get_zero M S
      have hlast : (sentineledArray M S)[n + 1]'(by simp [hS'.2]) = ((M + 1 : ℕ) : ℤ) :=
        sentineledArray_get_last_of_card M S hS'.2
      have hbound := interpolationSearchLoop_steps_le_countGt (arr := sentineledArray M S)
        (target := (x : ℤ)) (left := 0) (right := n + 1) (by simp [hS'.2]) (Nat.zero_le _)
        hstrict (by rw [h0, hlast]; omega) (by rw [h0, hlast]; omega)
      rw [sentineledArray_countGt hS hx1 hxM, h0, hlast] at hbound
      have hprobe : interpolationProbe 0 (n + 1) 0 ((M + 1 : ℕ) : ℤ) (x : ℤ) =
          (x * (n + 1)) / (M + 1) :=
        interpolationProbe_zero_nat (n + 1) (M + 1) x
      rw [hprobe, ← sentineledSteps_eq_loop hS'.2] at hbound
      have hq_le : (x * (n + 1)) / (M + 1) ≤ n + 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have : x * (n + 1) ≤ (M + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have hrem_le : ((n + 1 - (x * (n + 1)) / (M + 1) : ℕ) : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * (1 - p) + 1 := by
        rw [Nat.cast_sub hq_le]
        have hgt : ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 ≤
            (((x * (n + 1)) / (M + 1) : ℕ) : ℝ) := by
          have hlt : x * (n + 1) < ((x * (n + 1)) / (M + 1) + 1) * (M + 1) := by
            simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (x * (n + 1)) (show 0 < M + 1 by omega)
          have hltR : ((x * (n + 1) : ℕ) : ℝ) <
              ((((x * (n + 1)) / (M + 1) : ℕ) : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) := by
            exact_mod_cast hlt
          rw [sub_le_iff_le_add, div_le_iff₀ hM1]
          linarith
        have hxp : ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * p := by
          simp only [p, Nat.cast_mul]; ring
        linarith
      have hcast : (sentineledSteps M x S : ℝ) ≤
          ((S.filter (x < ·)).card : ℝ) + 1 +
            ((n + 1 - (x * (n + 1)) / (M + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hbound
      linarith
    have hsum_le : ∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ) ≤
        (∑ S ∈ uniformSubsets n M, ((S.filter (x < ·)).card : ℝ)) +
          (((n + 1 : ℕ) : ℝ) * (1 - p) + 3) * (M.choose n : ℝ) := by
      calc
        ∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ)
            ≤ ∑ S ∈ uniformSubsets n M,
                (((S.filter (x < ·)).card : ℝ) + (((n + 1 : ℕ) : ℝ) * (1 - p) + 3)) :=
              Finset.sum_le_sum fun S hS ↦ by linarith [hpt S hS]
        _ = (∑ S ∈ uniformSubsets n M, ((S.filter (x < ·)).card : ℝ)) +
              (((n + 1 : ℕ) : ℝ) * (1 - p) + 3) * (M.choose n : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_uniformSubsets,
                mul_comm]
    unfold expectedSentineledSteps
    have hdiv : (∑ S ∈ uniformSubsets n M, (sentineledSteps M x S : ℝ)) / (M.choose n : ℝ) ≤
        (∑ S ∈ uniformSubsets n M, ((S.filter (x < ·)).card : ℝ)) / (M.choose n : ℝ) +
          (((n + 1 : ℕ) : ℝ) * (1 - p) + 3) := by
      rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
      exact hsum_le
    rw [expected_countGt_uniformSubsets hnM hx1 hxM] at hdiv
    have hrank_le : (n : ℝ) * ((M - x : ℕ) : ℝ) / (M : ℝ) ≤ (n : ℝ) * (1 - p) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have h1p : 1 - p = ((M + 1 - x : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        simp only [p]
        rw [Nat.cast_sub (by omega : x ≤ M + 1)]
        field_simp [hM1.ne']
      rw [h1p, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      rw [div_le_div_iff₀ hMpos hM1]
      rw [Nat.cast_sub hxM, Nat.cast_sub (by omega : x ≤ M + 1)]
      push_cast
      have hx1' : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx1
      nlinarith
    have h1p_le1 : 1 - p ≤ 1 := by
      have hp0 : 0 ≤ p := by positivity
      linarith
    have hcast_n1 : ((n + 1 : ℕ) : ℝ) * (1 - p) = (n : ℝ) * (1 - p) + (1 - p) := by
      push_cast; ring
    linarith
  unfold rankPotential
  by_cases hp : p ≤ 1 - p
  · rw [min_eq_left hp]; exact hleft_exp
  · rw [min_eq_right (le_of_not_ge hp)]; exact hright_exp

/-- Moment bound on expected post-probe potential via Cauchy–Schwarz and exact order-statistic
variance: `E[((n + 1) / (M + 1)) * |Y_k - x|] ≤ 1 + √(rankPotential n M x + 2)`. -/
theorem expected_scaled_deviation_le {n M x : ℕ} (hnM : n ≤ M) (hx1 : 1 ≤ x) (hxM : x ≤ M)
    {k : ℕ} (hk : k = (x * (n + 1)) / (M + 1)) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ y ∈ Finset.Icc 1 M,
        pivotWeight n M k y *
          (((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) * |(y : ℝ) - (x : ℝ)|) ≤
      1 + Real.sqrt (rankPotential n M x + 2) := by
  set α : ℝ := ((n + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)
  set μ_y : ℝ := (k : ℝ) * ((M + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
  set p : ℝ := (x : ℝ) / ((M + 1 : ℕ) : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hw1 : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y = 1 :=
    sum_pivotWeight hk1 hkn hnM
  have hk_le_pn1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * p := by
    rw [show ((n + 1 : ℕ) : ℝ) * p = ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by
      simp only [p, Nat.cast_mul]; ring, le_div_iff₀ hM1, hk]
    exact_mod_cast Nat.div_mul_le_self (x * (n + 1)) (M + 1)
  have hk_gt_pn1 : ((n + 1 : ℕ) : ℝ) * p - 1 < (k : ℝ) := by
    rw [show ((n + 1 : ℕ) : ℝ) * p = ((x * (n + 1) : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) by
      simp only [p, Nat.cast_mul]; ring, sub_lt_iff_lt_add, div_lt_iff₀ hM1, hk]
    have hlt : x * (n + 1) < ((x * (n + 1)) / (M + 1) + 1) * (M + 1) := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (x * (n + 1)) (show 0 < M + 1 by omega)
    exact_mod_cast hlt
  have hbias : α * |μ_y - (x : ℝ)| ≤ 1 := by
    have hmul : α * (μ_y - (x : ℝ)) = (k : ℝ) - ((n + 1 : ℕ) : ℝ) * p := by
      simp only [α, μ_y, p]
      field_simp [hM1.ne', hn1.ne']
    rw [← abs_of_nonneg hα_nn, ← abs_mul, hmul, abs_le]
    constructor <;> linarith
  have htri : ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (α * |(y : ℝ) - (x : ℝ)|) ≤
      α * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y|) + 1 := by
    calc
      ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (α * |(y : ℝ) - (x : ℝ)|)
          ≤ ∑ y ∈ Finset.Icc 1 M,
              (pivotWeight n M k y * (α * |(y : ℝ) - μ_y|) + pivotWeight n M k y * 1) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            have hw := pivotWeight_nonneg n M k y
            have h1 : |(y : ℝ) - (x : ℝ)| ≤ |(y : ℝ) - μ_y| + |μ_y - (x : ℝ)| := by
              simpa using abs_sub_le (y : ℝ) μ_y (x : ℝ)
            have h2 : α * |(y : ℝ) - (x : ℝ)| ≤ α * |(y : ℝ) - μ_y| + 1 := by
              have := mul_le_mul_of_nonneg_left h1 hα_nn
              linarith
            nlinarith
      _ = (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * (α * |(y : ℝ) - μ_y|)) +
            (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * 1) := Finset.sum_add_distrib
      _ = α * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y|) + 1 := by
            rw [Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun y _ ↦ by ring
            · simp [hw1]
  have hcs : (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y|) ^ 2 ≤
      ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) - μ_y) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
      (fun y ↦ Real.sqrt (pivotWeight n M k y))
      (fun y ↦ Real.sqrt (pivotWeight n M k y) * |(y : ℝ) - μ_y|)
    have hlhs : ∑ y ∈ Finset.Icc 1 M,
        Real.sqrt (pivotWeight n M k y) *
          (Real.sqrt (pivotWeight n M k y) * |(y : ℝ) - μ_y|) =
        ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y| := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (pivotWeight_nonneg n M k y)]
    have hrhs1 : ∑ y ∈ Finset.Icc 1 M, (Real.sqrt (pivotWeight n M k y)) ^ 2 = 1 := by
      rw [← hw1]
      exact Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (pivotWeight_nonneg n M k y)
    have hrhs2 : ∑ y ∈ Finset.Icc 1 M,
        (Real.sqrt (pivotWeight n M k y) * |(y : ℝ) - μ_y|) ^ 2 =
        ∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) - μ_y) ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (pivotWeight_nonneg n M k y), sq_abs]
    rw [hlhs, hrhs1, hrhs2, one_mul] at h
    exact h
  have hvar_scaled : α ^ 2 * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * ((y : ℝ) - μ_y) ^ 2) ≤
      rankPotential n M x + 2 := by
    rw [orderStat_variance hk1 hkn hnM]
    have hsimp : α ^ 2 *
        ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((M - n : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ))) =
        ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
          (((M - n : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
      simp only [α]
      field_simp [hM1.ne', hn1.ne', hn2.ne']
    rw [hsimp]
    have hM_ratio : ((M - n : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hM1]; exact_mod_cast (show M - n ≤ M + 1 by omega)
    have hkn_nn : 0 ≤ (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by positivity
    have hdropM : ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
        (((M - n : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤
        (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right hkn_nn hM_ratio
    have hbound_mu : (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤
        rankPotential n M x + 2 := by
      unfold rankPotential
      by_cases hp : p ≤ 1 - p
      · rw [min_eq_left hp]
        have hk_le : (k : ℝ) ≤ (n : ℝ) * p + 1 := by
          have hp1 : p ≤ 1 := by rw [div_le_one hM1]; exact_mod_cast (show x ≤ M + 1 by omega)
          have hmul : ((n + 1 : ℕ) : ℝ) * p = (n : ℝ) * p + p := by push_cast; ring
          linarith
        have hfac : ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hn2]; exact_mod_cast (show n + 1 - k ≤ n + 2 by omega)
        calc
          (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
              = (k : ℝ) * (((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by ring
          _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg k)
          _ ≤ (n : ℝ) * p + 2 := by linarith
      · rw [min_eq_right (le_of_not_ge hp)]
        have hnk_le : ((n + 1 - k : ℕ) : ℝ) ≤ (n : ℝ) * (1 - p) + 2 := by
          have hp0 : 0 ≤ p := by positivity
          have h1p1 : 1 - p ≤ 1 := by linarith
          rw [Nat.cast_sub (by omega : k ≤ n + 1)]
          have hmul : ((n + 1 : ℕ) : ℝ) * (1 - p) = ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * p := by
            ring
          have hmul2 : ((n + 1 : ℕ) : ℝ) * (1 - p) = (n : ℝ) * (1 - p) + (1 - p) := by
            push_cast; ring
          linarith
        have hfac : (k : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hn2]; exact_mod_cast (show k ≤ n + 2 by omega)
        calc
          (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
              = ((n + 1 - k : ℕ) : ℝ) * ((k : ℝ) / ((n + 2 : ℕ) : ℝ)) := by ring
          _ ≤ ((n + 1 - k : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
          _ ≤ (n : ℝ) * (1 - p) + 2 := by linarith
    exact le_trans hdropM hbound_mu
  have hsq : (α * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y|)) ^ 2 ≤
      rankPotential n M x + 2 := by
    rw [mul_pow]
    exact le_trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg α)) hvar_scaled
  have hsqrt : α * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y|) ≤
      Real.sqrt (rankPotential n M x + 2) := by
    have hnn : 0 ≤ α * (∑ y ∈ Finset.Icc 1 M, pivotWeight n M k y * |(y : ℝ) - μ_y|) :=
      mul_nonneg hα_nn (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (pivotWeight_nonneg n M k y) (abs_nonneg _))
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  linarith

end Papers.arxiv_2311_07826
