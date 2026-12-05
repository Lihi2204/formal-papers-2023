module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2301_04736.BernoulliMap
public import Papers.arxiv_2301_04736.Defs
public import Papers.arxiv_2301_04736.MainTheorems
public import Papers.arxiv_2301_04736.SymbolicModels

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Intended-Domain Witnesses and Concrete Dynamical Examples

Concrete non-degenerate instantiations of the main convergence, divergence, and Ahlfors-regular
twisted recurrence theorems from Jiajie Zheng's paper
*"Twisted recurrence for dynamical systems with exponential decay of correlations"*
(`arXiv:2301.04736`), verified on `[0, 1]` under standard Lean axioms:

- **Non-monotone piecewise-regular twist**: the symmetric tent twist `tentTwist` on `I`, showing
  `¬ Monotone tentTwist` and `¬ Antitone tentTwist`, while establishing `IsPiecewiseLipschitz`
  and `IsPiecewiseMonotone`.
- **Lebesgue doubling system `(restrictIccVolume, betaMapI 2)`**: witnesses for the convergence and
  divergence theorems with `tentTwist`, and for the Ahlfors `1`-regular metric recurrence
  dichotomy.
- **Biased dyadic Bernoulli system `(dyadicBernoulliMeasure (1 / 3), betaMapI 2)`**: witness for
  the convergence and divergence theorems on a genuinely upper Ahlfors regular, non-Ahlfors
  regular invariant measure.
- **Middle-third Cantor system `(middleThirdCantorMeasure, betaMapI 3)`**: witness for the
  Ahlfors `(log 2 / log 3)`-regular convergence and divergence corollaries using the nontrivial
  antitone reflection twist `unitInterval.symm` preserving the Cantor support.

## Main declarations

- **Non-monotone twist & tail divergence**: `tentTwist`, `tentTwist_def`, `not_monotone_tentTwist`,
  `not_antitone_tentTwist`, `isPiecewiseLipschitz_tentTwist`, `isPiecewiseMonotone_tentTwist`,
  `limsup_const_div_add_two_eq_top`.
- **Lebesgue witnesses**: `measure_twistedRecurrenceSet_betaMapI_two_tent_eq_zero`,
  `measure_twistedRecurrenceSet_betaMapI_two_tent_eq_one`,
  `measure_metricRecurrenceSet_betaMapI_two_tent_eq_zero`,
  `measure_metricRecurrenceSet_betaMapI_two_tent_eq_one`.
- **Biased Bernoulli witnesses**: `measure_twistedRecurrenceSet_dyadicBernoulli_eq_zero`,
  `measure_twistedRecurrenceSet_dyadicBernoulli_eq_one`.
- **Middle-third Cantor witnesses**: `support_middleThirdCantorMeasure_eq_range`,
  `ae_unitInterval_symm_mem_support_middleThirdCantorMeasure`,
  `measure_metricRecurrenceSet_cantor_symm_eq_zero`,
  `measure_metricRecurrenceSet_cantor_symm_eq_one`.

## Source correspondence

- `main.tex`:
  - Intended-domain instantiations of Section 1 (`thm1`, `thm2`, `cor1`): all witness theorems in
    this module.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Non-Monotone Piecewise-Regular Twist and Divergence Helpers -/

section Helpers

/-- Symmetric tent twist `x ↦ 1 - |2 x - 1|` on `I := Set.Icc (0 : ℝ) 1`. -/
def tentTwist (x : I) : I :=
  ⟨1 - |2 * (x : ℝ) - 1|,
    by
      have hlo : -1 ≤ 2 * (x : ℝ) - 1 := by linarith [x.2.1]
      have hhi : 2 * (x : ℝ) - 1 ≤ 1 := by linarith [x.2.2]
      linarith [abs_le.mpr ⟨hlo, hhi⟩],
    by linarith [abs_nonneg (2 * (x : ℝ) - 1)]⟩

/-- Definitional unfolding of `tentTwist`. -/
theorem tentTwist_def (x : I) :
    tentTwist x = ⟨1 - |2 * (x : ℝ) - 1|,
      by
        have hlo : -1 ≤ 2 * (x : ℝ) - 1 := by linarith [x.2.1]
        have hhi : 2 * (x : ℝ) - 1 ≤ 1 := by linarith [x.2.2]
        linarith [abs_le.mpr ⟨hlo, hhi⟩],
      by linarith [abs_nonneg (2 * (x : ℝ) - 1)]⟩ := rfl

/-- Coercion of `tentTwist x` to `ℝ`. -/
@[simp, grind =]
theorem coe_tentTwist (x : I) : (tentTwist x : ℝ) = 1 - |2 * (x : ℝ) - 1| := rfl

/-- `tentTwist` is not globally monotone on `I`. -/
theorem not_monotone_tentTwist : ¬ Monotone tentTwist := by
  intro hmono
  have hle : (⟨1 / 2, by norm_num⟩ : I) ≤ (1 : I) := by
    rw [← Subtype.coe_le_coe]
    norm_num
  have hval := Subtype.coe_le_coe.mpr (hmono hle)
  simp only [coe_tentTwist, Set.Icc.coe_one] at hval
  norm_num at hval

/-- `tentTwist` is not globally antitone on `I`. -/
theorem not_antitone_tentTwist : ¬ Antitone tentTwist := by
  intro hanti
  have hle : (0 : I) ≤ ⟨1 / 2, by norm_num⟩ := by
    rw [← Subtype.coe_le_coe]
    norm_num
  have hval := Subtype.coe_le_coe.mpr (hanti hle)
  simp only [coe_tentTwist, Set.Icc.coe_zero] at hval
  norm_num at hval

/-- `tentTwist` is `2`-Lipschitz on `I`. -/
theorem lipschitzWith_tentTwist : LipschitzWith 2 tentTwist := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  simp only [coe_tentTwist]
  have heq :
      (1 - |2 * (x : ℝ) - 1|) - (1 - |2 * (y : ℝ) - 1|) =
        -(|2 * (x : ℝ) - 1| - |2 * (y : ℝ) - 1|) := by ring
  rw [heq, abs_neg]
  calc
    |(|2 * (x : ℝ) - 1| - |2 * (y : ℝ) - 1|)|
        ≤ |(2 * (x : ℝ) - 1) - (2 * (y : ℝ) - 1)| := abs_abs_sub_abs_le _ _
    _ = |2 * ((x : ℝ) - y)| := by ring_nf
    _ = 2 * |(x : ℝ) - y| := by rw [abs_mul, abs_of_pos (by norm_num)]

/-- `tentTwist` is piecewise Lipschitz on `I`. -/
theorem isPiecewiseLipschitz_tentTwist : IsPiecewiseLipschitz tentTwist := by
  rw [isPiecewiseLipschitz_iff]
  refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
    Set.sUnion_singleton _, fun s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hs]
  exact ⟨Set.ordConnected_univ, 2, lipschitzWith_tentTwist.lipschitzOnWith⟩

/-- `tentTwist` is piecewise monotone on `I` via `[0, 1/2]` and `(1/2, 1]`. -/
theorem isPiecewiseMonotone_tentTwist : IsPiecewiseMonotone tentTwist := by
  rw [isPiecewiseMonotone_iff]
  let S₁ : Set I := {x : I | (x : ℝ) ≤ 1 / 2}
  let S₂ : Set I := {x : I | 1 / 2 < (x : ℝ)}
  refine ⟨{S₁, S₂}, (Set.toFinite ({S₁, S₂} : Set (Set I))).countable, ?_, ?_, ?_⟩
  · refine Set.PairwiseDisjoint.insert (Set.pairwiseDisjoint_singleton _ _) fun t ht hne ↦ ?_
    rw [Set.mem_singleton_iff.mp ht]
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change (x : ℝ) ≤ 1 / 2 at hx1
    change 1 / 2 < (x : ℝ) at hx2
    exact (not_le_of_gt hx2) hx1
  · ext x
    simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_univ, iff_true,
      Set.mem_ofPred_eq, S₁, S₂]
    exact le_or_gt (x : ℝ) (1 / 2)
  · intro s hs
    rcases hs with rfl | hs2
    · refine ⟨⟨fun a ha b hb x hx ↦ ?_⟩, Or.inl fun x hx y hy hxy ↦ ?_⟩
      · exact (Subtype.coe_le_coe.mpr hx.2).trans hb
      · rw [← Subtype.coe_le_coe]
        change (x : ℝ) ≤ 1 / 2 at hx
        change (y : ℝ) ≤ 1 / 2 at hy
        have hx0 : 2 * (x : ℝ) - 1 ≤ 0 := by linarith
        have hy0 : 2 * (y : ℝ) - 1 ≤ 0 := by linarith
        simp only [coe_tentTwist, abs_of_nonpos hx0, abs_of_nonpos hy0]
        linarith [Subtype.coe_le_coe.mpr hxy]
    · rw [Set.mem_singleton_iff.mp hs2]
      refine ⟨⟨fun a ha b hb x hx ↦ ?_⟩, Or.inr fun x hx y hy hxy ↦ ?_⟩
      · exact ha.trans_le (Subtype.coe_le_coe.mpr hx.1)
      · rw [← Subtype.coe_le_coe]
        change 1 / 2 < (x : ℝ) at hx
        change 1 / 2 < (y : ℝ) at hy
        have hx0 : 0 ≤ 2 * (x : ℝ) - 1 := by linarith
        have hy0 : 0 ≤ 2 * (y : ℝ) - 1 := by linarith
        simp only [coe_tentTwist, abs_of_nonneg hx0, abs_of_nonneg hy0]
        linarith [Subtype.coe_le_coe.mpr hxy]

private lemma summable_one_div_four_mul_add_two_sq :
    Summable (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 2) ^ 2)) := by
  have h2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
    simp [one_div]
  have hshift : Summable (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) ^ 2)) :=
    h2.comp_injective (add_left_injective 2)
  have heq : (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 2) ^ 2)) =
      fun n ↦ (1 / 4 : ℝ) * (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
    ext n
    push_cast
    field_simp
  rw [heq]
  exact hshift.mul_left _

/-- Divergence of logarithmic tails `∑_{n = ⌊q log N⌋}^N c / (n + 2)` for every `c > 0`. -/
theorem limsup_const_div_add_two_eq_top {c : ℝ} (hc : 0 < c) :
    ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
  intro q hq
  have hlog_sub : ∀ a b : ℕ, a ≤ b →
      Real.log ((b : ℝ) + 3) - Real.log ((a : ℝ) + 2) ≤
        ∑ n ∈ Finset.Icc a b, 1 / ((n : ℝ) + 2) := by
    intro a b hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.le_zero.mp hab
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, zero_add]
      have hpos : (0 : ℝ) < 3 / 2 := by norm_num
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by norm_num) (by norm_num)] at hle
      linarith
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp only [Finset.Icc_self, Finset.sum_singleton]
        have hpos : (0 : ℝ) < (((b + 1 : ℕ) : ℝ) + 3) / (((b + 1 : ℕ) : ℝ) + 2) := by positivity
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by positivity)] at hle
        have heq1 : (((b + 1 : ℕ) : ℝ) + 3) / (((b + 1 : ℕ) : ℝ) + 2) - 1 =
            1 / (((b + 1 : ℕ) : ℝ) + 2) := by
          push_cast
          field_simp
          ring
        linarith
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        have hih := ih hab'
        have hsplit : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : b + 1 ∉ Finset.Icc a b := by
          simp only [Finset.mem_Icc, not_and, not_le]
          intro _
          omega
        rw [hsplit, Finset.sum_insert hnot]
        have hpos : (0 : ℝ) < (((b + 1 : ℕ) : ℝ) + 3) / (((b + 1 : ℕ) : ℝ) + 2) := by positivity
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by positivity)] at hle
        have hcast : ((b : ℝ) + 3) = (((b + 1 : ℕ) : ℝ) + 2) := by push_cast; ring
        have heq1 : (((b + 1 : ℕ) : ℝ) + 3) / (((b + 1 : ℕ) : ℝ) + 2) - 1 =
            1 / (((b + 1 : ℕ) : ℝ) + 2) := by
          push_cast
          field_simp
          ring
        rw [hcast] at hih
        linarith
  have htend_logN : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let N₀ : ℕ := max (Nat.ceil ((4 * q + 2) ^ 4) + 1) 16
  have hbound_ev : ∀ N ≥ N₀,
      (c / 2) * Real.log ((N : ℝ) + 3) ≤
        ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2) := by
    intro N hN
    have hN16 : 16 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hceil : (4 * q + 2) ^ 4 ≤ (N : ℝ) := by
      have h1 : Nat.ceil ((4 * q + 2) ^ 4) ≤ N := by
        have hle := (le_max_left (Nat.ceil ((4 * q + 2) ^ 4) + 1) 16).trans hN
        omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    let x : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
    have hx_ge1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have h4q_le_x : 4 * q + 2 ≤ x := by
      have h1 : ((4 * q + 2) ^ 4) ^ (1 / 4 : ℝ) ≤ x :=
        Real.rpow_le_rpow (by positivity) hceil (by norm_num)
      rwa [← Real.rpow_natCast (4 * q + 2) 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hx4 : x ^ 4 = (N : ℝ) := by
      dsimp [x]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le,
        show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hx2_sqrt : x ^ 2 = Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      dsimp [x]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
      congr 1
      norm_num
    have hlog_N : Real.log N ≤ 4 * x := by
      have hx_log : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
      have hN_eq : (N : ℝ) = x ^ 4 := hx4.symm
      rw [hN_eq, Real.log_pow]
      push_cast
      linarith
    have hqlog_le : q * Real.log N + 2 ≤ Real.sqrt ((N : ℝ) + 3) := by
      have h1 : q * Real.log N + 2 ≤ (4 * q + 2) * x := by
        have hqm : q * Real.log N ≤ 4 * q * x := by nlinarith [hq]
        nlinarith
      have h2 : (4 * q + 2) * x ≤ x * x := mul_le_mul_of_nonneg_right h4q_le_x hx_pos.le
      have h3 : x * x = Real.sqrt N := by rw [← sq, hx2_sqrt]
      have h4 : Real.sqrt N ≤ Real.sqrt ((N : ℝ) + 3) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have ha_le_sqrt : (⌊q * Real.log N⌋₊ : ℝ) + 2 ≤ Real.sqrt ((N : ℝ) + 3) := by
      have hfloor_nn : 0 ≤ q * Real.log N :=
        mul_nonneg hq.le (Real.log_nonneg hN1)
      exact (add_le_add_left (Nat.floor_le hfloor_nn) 2).trans hqlog_le
    have ha_le_N : ⌊q * Real.log N⌋₊ ≤ N := by
      have hsqrt_le : Real.sqrt ((N : ℝ) + 3) ≤ (N : ℝ) + 2 := by
        have hpos : 0 ≤ (N : ℝ) + 2 := by positivity
        rw [Real.sqrt_le_left hpos]
        nlinarith [hN1]
      have hcast : (⌊q * Real.log N⌋₊ : ℝ) + 2 ≤ (N : ℝ) + 2 := ha_le_sqrt.trans hsqrt_le
      exact_mod_cast (by linarith : (⌊q * Real.log N⌋₊ : ℝ) ≤ N)
    have hlog_cmp : Real.log ((⌊q * Real.log N⌋₊ : ℝ) + 2) ≤ Real.log (Real.sqrt ((N : ℝ) + 3)) :=
      Real.log_le_log (by positivity) ha_le_sqrt
    have hlog_sqrt : Real.log (Real.sqrt ((N : ℝ) + 3)) = (1 / 2) * Real.log ((N : ℝ) + 3) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
    have hsum1 := hlog_sub ⌊q * Real.log N⌋₊ N ha_le_N
    have hhalf : (1 / 2) * Real.log ((N : ℝ) + 3) ≤
        ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, 1 / ((n : ℝ) + 2) := by
      linarith
    have heq_sum :
        ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2) =
          c * ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, 1 / ((n : ℝ) + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [heq_sum]
    nlinarith
  have htend_rhs : Tendsto (fun N : ℕ ↦ (c / 2) * Real.log ((N : ℝ) + 3)) atTop atTop :=
    htend_logN.const_mul_atTop (half_pos hc)
  have htend_sum :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2))
        atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨N₀, hbound_ev⟩) htend_rhs
  by_contra hne
  have hlt : Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2) : ℝ) : EReal))
      Filter.atTop < ⊤ := lt_top_iff_ne_top.mpr hne
  rw [Filter.limsup_eq, sInf_lt_iff] at hlt
  obtain ⟨a, ha_ev, ha_lt⟩ := hlt
  change ∀ᶠ N : ℕ in atTop,
    ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2) : ℝ) : EReal) ≤ a at ha_ev
  induction a using EReal.rec with
  | bot =>
    obtain ⟨N, hN⟩ := ha_ev.exists
    exact absurd hN (EReal.bot_lt_coe _).not_ge
  | coe r =>
    have hle_r : ∀ᶠ N : ℕ in atTop,
        ∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, c / ((n : ℝ) + 2) ≤ r :=
      ha_ev.mono fun (N : ℕ) hN ↦ EReal.coe_le_coe_iff.mp hN
    obtain ⟨N, hNr, hNr1⟩ := (hle_r.and (htend_sum.eventually_gt_atTop r)).exists
    exact absurd hNr hNr1.not_ge
  | top =>
    exact absurd ha_lt (lt_irrefl ⊤)

end Helpers

/-! ### Lebesgue Doubling Model `(restrictIccVolume, betaMapI 2)` -/

section LebesgueExamples

/-- Convergence theorem witness on `(restrictIccVolume, betaMapI 2)` with the non-monotone
piecewise-regular tent twist `tentTwist` and `M n = 1 / (4 * (n + 2) ^ 2)`. -/
theorem measure_twistedRecurrenceSet_betaMapI_two_tent_eq_zero :
    restrictIccVolume
      (twistedRecurrenceSet (betaMapI 2) restrictIccVolume
        (fun n ↦ 1 / (4 * ((n : ℝ) + 2) ^ 2)) tentTwist) = 0 := by
  have hT := measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
  have hp := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hp_sum : Summable (fun n : ℕ ↦ 2 * ((2 : ℝ)⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hM : ∀ n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact measure_twistedRecurrenceSet_eq_zero hT hp hp_sum
    hasBallRadiusProperty_restrictIccVolume hM isPiecewiseLipschitz_tentTwist
    isPiecewiseMonotone_tentTwist summable_one_div_four_mul_add_two_sq

/-- Divergence theorem witness on `(restrictIccVolume, betaMapI 2)` with the non-monotone
piecewise-regular tent twist `tentTwist` and `M n = 1 / (3 * (n + 2))`. -/
theorem measure_twistedRecurrenceSet_betaMapI_two_tent_eq_one :
    restrictIccVolume
      (twistedRecurrenceSet (betaMapI 2) restrictIccVolume
        (fun n ↦ 1 / (3 * ((n : ℝ) + 2))) tentTwist) = 1 := by
  have hT := measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
  have hp := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hM : ∀ n : ℕ, 1 / (3 * ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, 1 / (3 * ((n : ℝ) + 2)) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
    have heq : (fun n : ℕ ↦ 1 / (3 * ((n : ℝ) + 2))) =
        fun n : ℕ ↦ (1 / 3 : ℝ) / ((n : ℝ) + 2) := by
      ext n
      exact (div_div 1 3 ((n : ℝ) + 2)).symm
    simp_rw [heq]
    exact limsup_const_div_add_two_eq_top (by norm_num)
  exact measure_twistedRecurrenceSet_eq_one hT (by norm_num) ⟨by norm_num, by norm_num⟩ hp
    isUpperAhlforsRegular_restrictIccVolume hM isPiecewiseLipschitz_tentTwist
    isPiecewiseMonotone_tentTwist hdiv

/-- Ahlfors `1`-regular convergence corollary witness on `(restrictIccVolume, betaMapI 2)` with
`tentTwist` and `ψ n = 1 / (4 * (n + 2) ^ 2)`. -/
theorem measure_metricRecurrenceSet_betaMapI_two_tent_eq_zero :
    restrictIccVolume
      (metricRecurrenceSet (betaMapI 2) (fun n ↦ 1 / (4 * ((n : ℝ) + 2) ^ 2)) tentTwist) = 0 := by
  have hT := measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
  have hp := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hψ_sum : Summable (fun n : ℕ ↦ (1 / (4 * ((n : ℝ) + 2) ^ 2)) ^ (1 : ℝ)) := by
    simp_rw [Real.rpow_one]
    exact summable_one_div_four_mul_add_two_sq
  exact measure_metricRecurrenceSet_eq_zero_of_ahlfors hT ⟨by norm_num, by norm_num⟩ hp
    isAhlforsRegular_restrictIccVolume isPiecewiseLipschitz_tentTwist
    isPiecewiseMonotone_tentTwist (fun _ ↦ by positivity) hψ_sum

/-- Ahlfors `1`-regular divergence corollary witness on `(restrictIccVolume, betaMapI 2)` with
`tentTwist` and `ψ n = 1 / (3 * (n + 2))`. -/
theorem measure_metricRecurrenceSet_betaMapI_two_tent_eq_one :
    restrictIccVolume
      (metricRecurrenceSet (betaMapI 2) (fun n ↦ 1 / (3 * ((n : ℝ) + 2))) tentTwist) = 1 := by
  have hT := measurePreserving_betaMapI_restrictIccVolume (b := 2) (by decide)
  have hp := hasL1BVCorrelationDecay_restrictIccVolume_betaMapI (b := 2) (by decide)
  have hsupp : ∀ᵐ x ∂restrictIccVolume, tentTwist x ∈ restrictIccVolume.support :=
    Eventually.of_forall fun x ↦ by rw [support_restrictIccVolume]; exact Set.mem_univ _
  have hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N,
        (1 / (3 * ((n : ℝ) + 2))) ^ (1 : ℝ) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
    have heq : (fun n : ℕ ↦ (1 / (3 * ((n : ℝ) + 2))) ^ (1 : ℝ)) =
        fun n : ℕ ↦ (1 / 3 : ℝ) / ((n : ℝ) + 2) := by
      ext n
      rw [Real.rpow_one]
      exact (div_div 1 3 ((n : ℝ) + 2)).symm
    simp_rw [heq]
    exact limsup_const_div_add_two_eq_top (by norm_num)
  exact measure_metricRecurrenceSet_eq_one_of_ahlfors hT (by norm_num) ⟨by norm_num, by norm_num⟩ hp
    isAhlforsRegular_restrictIccVolume isPiecewiseLipschitz_tentTwist
    isPiecewiseMonotone_tentTwist hsupp (fun _ ↦ by positivity) hdiv

end LebesgueExamples

/-! ### Biased Dyadic Bernoulli Model `(dyadicBernoulliMeasure (1 / 3), betaMapI 2)` -/

section BiasedBernoulliExamples

/-- Convergence theorem witness on `(dyadicBernoulliMeasure (1 / 3), betaMapI 2)` with
`tentTwist` and `M n = 1 / (4 * (n + 2) ^ 2)`. -/
theorem measure_twistedRecurrenceSet_dyadicBernoulli_eq_zero :
    let w : I := ⟨1 / 3, by norm_num⟩
    dyadicBernoulliMeasure w
      (twistedRecurrenceSet (betaMapI 2) (dyadicBernoulliMeasure w)
        (fun n ↦ 1 / (4 * ((n : ℝ) + 2) ^ 2)) tentTwist) = 0 := by
  let w : I := ⟨1 / 3, by norm_num⟩
  have hw : (w : ℝ) ∈ Set.Ioo 0 1 := by simp [w]; norm_num
  have hT := measurePreserving_betaMapI_dyadicBernoulliMeasure hw
  have hp := hasL1BVCorrelationDecay_dyadicBernoulliMeasure hw
  have hmax : max (w : ℝ) (1 - w) ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [w]
    constructor <;> norm_num
  have hp_sum : Summable (fun n : ℕ ↦ 2 * (max (w : ℝ) (1 - w)) ^ n) :=
    (summable_geometric_of_lt_one hmax.1.le hmax.2).mul_left 2
  have hM : ∀ n : ℕ, 1 / (4 * ((n : ℝ) + 2) ^ 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact measure_twistedRecurrenceSet_eq_zero hT hp hp_sum
    (hasBallRadiusProperty_dyadicBernoulliMeasure hw) hM isPiecewiseLipschitz_tentTwist
    isPiecewiseMonotone_tentTwist summable_one_div_four_mul_add_two_sq

/-- Divergence theorem witness on `(dyadicBernoulliMeasure (1 / 3), betaMapI 2)` (an upper
Ahlfors regular measure without matching lower bound) with `tentTwist` and
`M n = 1 / (3 * (n + 2))`. -/
theorem measure_twistedRecurrenceSet_dyadicBernoulli_eq_one :
    let w : I := ⟨1 / 3, by norm_num⟩
    dyadicBernoulliMeasure w
      (twistedRecurrenceSet (betaMapI 2) (dyadicBernoulliMeasure w)
        (fun n ↦ 1 / (3 * ((n : ℝ) + 2))) tentTwist) = 1 := by
  let w : I := ⟨1 / 3, by norm_num⟩
  have hw : (w : ℝ) ∈ Set.Ioo 0 1 := by simp [w]; norm_num
  have hT := measurePreserving_betaMapI_dyadicBernoulliMeasure hw
  have hp := hasL1BVCorrelationDecay_dyadicBernoulliMeasure hw
  have hmax : max (w : ℝ) (1 - w) ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [w]
    constructor <;> norm_num
  have hM : ∀ n : ℕ, 1 / (3 * ((n : ℝ) + 2)) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, 1 / (3 * ((n : ℝ) + 2)) : ℝ) : EReal))
      Filter.atTop = ⊤ := by
    have heq : (fun n : ℕ ↦ 1 / (3 * ((n : ℝ) + 2))) =
        fun n : ℕ ↦ (1 / 3 : ℝ) / ((n : ℝ) + 2) := by
      ext n
      exact (div_div 1 3 ((n : ℝ) + 2)).symm
    simp_rw [heq]
    exact limsup_const_div_add_two_eq_top (by norm_num)
  exact measure_twistedRecurrenceSet_eq_one hT (by norm_num) hmax hp
    (isUpperAhlforsRegular_dyadicBernoulliMeasure hw) hM isPiecewiseLipschitz_tentTwist
    isPiecewiseMonotone_tentTwist hdiv

end BiasedBernoulliExamples

/-! ### Middle-Third Cantor Model `(middleThirdCantorMeasure, betaMapI 3)` -/

section CantorExamples

/-- The topological support of `middleThirdCantorMeasure` equals the image of `digitMap 3 0 2`. -/
theorem support_middleThirdCantorMeasure_eq_range :
    middleThirdCantorMeasure.support =
      Set.range (digitMap 3 0 2 (by decide) (by decide) (by decide)) := by
  let φ := digitMap 3 0 2 (by decide) (by decide) (by decide)
  have hφ_cont := continuous_digitMap 3 0 2 (by decide) (by decide) (by decide)
  have hφ_meas := measurable_digitMap 3 0 2 (by decide) (by decide) (by decide)
  ext x
  constructor
  · intro hx
    by_contra hx_not
    have hopen : IsOpen (Set.range φ)ᶜ := (isCompact_range hφ_cont).isClosed.isOpen_compl
    exact ((Measure.mem_support_iff_forall x).mp hx _ (hopen.mem_nhds hx_not)).ne' (by
      rw [middleThirdCantorMeasure_def, symbolicMeasure_def, Measure.map_apply hφ_meas
        hopen.measurableSet, show φ ⁻¹' (Set.range φ)ᶜ = ∅ by ext ω; simp, measure_empty])
  · rintro ⟨ω, rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹)
      (by norm_num)).eventually (gt_mem_nhds hr_pos)).exists
    let τ : Fin n → Bool := fun k ↦ ω k.1
    have hcyl_sub : cylSetGen n τ ⊆ φ ⁻¹' Metric.ball (φ ω) r := fun ω' hω' ↦ by
      have h1 := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
        (boolDigit_lt (b := 3) (by decide) (by decide)) hω'
      have h2 := digitSeqGen_mem_Icc_of_mem_cyl (by decide : 2 ≤ 3) (boolDigit 0 2)
        (boolDigit_lt (b := 3) (by decide) (by decide))
        (show ω ∈ cylSetGen n τ from fun _ ↦ rfl)
      have hdist : dist (φ ω') (φ ω) < r := by
        rw [Subtype.dist_eq, Real.dist_eq, coe_digitMap, coe_digitMap, digitSeq_eq_digitSeqGen,
          digitSeq_eq_digitSeqGen]
        have habs : |digitSeqGen 3 (boolDigit 0 2) ω' - digitSeqGen 3 (boolDigit 0 2) ω| ≤
            ((3 : ℝ)⁻¹) ^ n := abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        exact habs.trans_lt hn
      exact hdist
    let w : I := ⟨1 / 2, by norm_num⟩
    have hcyl_pos : 0 < bernoulliSeqMeasure w (cylSetGen n τ) := by
      rw [bernoulliSeqMeasure_def, measure_cylSetGen,
        Finset.prod_congr rfl fun k _ ↦ bernoulliMeasure_half_singleton (τ k),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) n
    have hball_pos : 0 < middleThirdCantorMeasure (Metric.ball (φ ω) r) := by
      rw [middleThirdCantorMeasure_def, symbolicMeasure_def, Measure.map_apply hφ_meas
        Metric.isOpen_ball.measurableSet]
      exact hcyl_pos.trans_le (measure_mono hcyl_sub)
    exact hball_pos.trans_le (measure_mono hr_sub)

/-- The reflection `unitInterval.symm` (`x ↦ 1 - x`) preserves the topological support of
`middleThirdCantorMeasure` almost everywhere (in fact, everywhere on the support). -/
theorem ae_unitInterval_symm_mem_support_middleThirdCantorMeasure :
    ∀ᵐ x ∂middleThirdCantorMeasure,
      unitInterval.symm x ∈ middleThirdCantorMeasure.support := by
  let φ := digitMap 3 0 2 (by decide) (by decide) (by decide)
  have hsymm : ∀ ω : ℕ → Bool, unitInterval.symm (φ ω) = φ (fun k ↦ !ω k) := by
    intro ω
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq, coe_digitMap, coe_digitMap, digitSeq_def, digitSeq_def]
    have hsum1 := summable_digitSeq (b := 3) (d₀ := 0) (d₁ := 2) (by decide) (by decide) (by decide)
      ω
    have hsum2 := summable_digitSeq (b := 3) (d₀ := 0) (d₁ := 2) (by decide) (by decide) (by decide)
      (fun k ↦ !ω k)
    have hadd :
        (∑' k : ℕ, ((if ω k then 2 else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1)) +
            (∑' k : ℕ, ((if !ω k then 2 else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1)) =
          1 := by
      rw [← hsum1.tsum_add hsum2]
      have hterm : (fun k : ℕ ↦
          ((if ω k then 2 else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1) +
            ((if !ω k then 2 else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1)) =
          fun k : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ k := by
        ext k
        cases ω k <;> simp [pow_succ'] <;> ring
      rw [hterm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  filter_upwards [Measure.support_mem_ae (μ := middleThirdCantorMeasure)] with x hx
  rw [support_middleThirdCantorMeasure_eq_range] at hx ⊢
  obtain ⟨ω, rfl⟩ := hx
  exact ⟨fun k ↦ !ω k, (hsymm ω).symm⟩

private lemma isPiecewiseLipschitz_unitInterval_symm :
    IsPiecewiseLipschitz unitInterval.symm := by
  rw [isPiecewiseLipschitz_iff]
  refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
    Set.sUnion_singleton _, fun s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hs]
  refine ⟨Set.ordConnected_univ, 1, lipschitzOnWith_univ.mpr ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Subtype.dist_eq,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, Real.dist_eq, Real.dist_eq]
  have heq : (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - y) := by ring
  rw [heq, abs_neg]

private lemma isPiecewiseMonotone_unitInterval_symm :
    IsPiecewiseMonotone unitInterval.symm := by
  rw [isPiecewiseMonotone_iff]
  refine ⟨{Set.univ}, Set.countable_singleton _, Set.pairwiseDisjoint_singleton _ _,
    Set.sUnion_singleton _, fun s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hs]
  exact ⟨Set.ordConnected_univ, Or.inr fun _ _ _ _ hxy ↦ unitInterval.symm_le_symm.mpr hxy⟩

/-- Ahlfors `(log 2 / log 3)`-regular convergence corollary witness on
`(middleThirdCantorMeasure, betaMapI 3)` with the antitone twist `unitInterval.symm` and
`ψ n = (1 / 4) ^ (n + 1)`. -/
theorem measure_metricRecurrenceSet_cantor_symm_eq_zero :
    middleThirdCantorMeasure
      (metricRecurrenceSet (betaMapI 3) (fun n ↦ (1 / 4 : ℝ) ^ (n + 1)) unitInterval.symm) =
      0 := by
  let δ : ℝ := Real.log 2 / Real.log 3
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  let r : ℝ := (1 / 4 : ℝ) ^ δ
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) δ
  have hr_lt : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hψ_sum : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ (n + 1)) ^ δ) := by
    have heq : (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ (n + 1)) ^ δ) = fun n : ℕ ↦ r * r ^ n := by
      ext n
      dsimp [r]
      rw [← Real.rpow_natCast (1 / 4 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 / 4 : ℝ) ^ δ) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left r
  exact measure_metricRecurrenceSet_eq_zero_of_ahlfors
    measurePreserving_betaMapI_middleThirdCantorMeasure ⟨by norm_num, by norm_num⟩
    hasL1BVCorrelationDecay_middleThirdCantorMeasure isAhlforsRegular_middleThirdCantorMeasure
    isPiecewiseLipschitz_unitInterval_symm isPiecewiseMonotone_unitInterval_symm
    (fun _ ↦ by positivity) hψ_sum

/-- Ahlfors `(log 2 / log 3)`-regular divergence corollary witness on
`(middleThirdCantorMeasure, betaMapI 3)` with the antitone twist `unitInterval.symm` and
`ψ n = 1 / (3 * Real.sqrt (n + 1))`. -/
theorem measure_metricRecurrenceSet_cantor_symm_eq_one :
    middleThirdCantorMeasure
      (metricRecurrenceSet (betaMapI 3) (fun n ↦ 1 / (3 * Real.sqrt ((n : ℝ) + 1)))
        unitInterval.symm) = 1 := by
  let δ : ℝ := Real.log 2 / Real.log 3
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hδ_pos : 0 < δ := div_pos (Real.log_pos (by norm_num)) hlog3
  have hδ_le1 : δ ≤ 1 := (div_le_one hlog3).mpr (Real.log_le_log (by norm_num) (by norm_num))
  have hterm_le : ∀ n : ℕ,
      1 / (3 * ((n : ℝ) + 2)) ≤ (1 / (3 * Real.sqrt ((n : ℝ) + 1))) ^ δ := by
    intro n
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hdiv_le : 1 / (3 * ((n : ℝ) + 2)) ≤ 1 / (3 * Real.sqrt ((n : ℝ) + 1)) := by
      gcongr
    have hbase_le1 : 1 / (3 * ((n : ℝ) + 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc
      1 / (3 * ((n : ℝ) + 2)) = (1 / (3 * ((n : ℝ) + 2))) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / (3 * ((n : ℝ) + 2))) ^ δ :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1 hδ_le1
      _ ≤ (1 / (3 * Real.sqrt ((n : ℝ) + 1))) ^ δ :=
          Real.rpow_le_rpow (by positivity) hdiv_le hδ_pos.le
  have hdiv : ∀ q > 0, Filter.limsup (fun N : ℕ ↦
      ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N,
        (1 / (3 * Real.sqrt ((n : ℝ) + 1))) ^ δ : ℝ) : EReal)) Filter.atTop = ⊤ := by
    intro q hq
    have hharm := limsup_const_div_add_two_eq_top (by norm_num : (0 : ℝ) < 1 / 3) q hq
    have hle : ∀ N : ℕ,
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, (1 / 3 : ℝ) / ((n : ℝ) + 2) : ℝ) : EReal) ≤
          ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N,
            (1 / (3 * Real.sqrt ((n : ℝ) + 1))) ^ δ : ℝ) : EReal) := by
      intro N
      refine EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [div_div]
      exact hterm_le n
    have hbd : IsBoundedUnder (· ≥ ·) Filter.atTop (fun N : ℕ ↦
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N, (1 / 3 : ℝ) / ((n : ℝ) + 2) : ℝ) : EReal)) :=
      isBoundedUnder_of ⟨⊥, fun _ ↦ bot_le⟩
    have hbd2 : IsBoundedUnder (· ≤ ·) Filter.atTop (fun N : ℕ ↦
        ((∑ n ∈ Finset.Icc ⌊q * Real.log N⌋₊ N,
          (1 / (3 * Real.sqrt ((n : ℝ) + 1))) ^ δ : ℝ) : EReal)) :=
      isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩
    have hmono := Filter.limsup_le_limsup (Eventually.of_forall hle) hbd.isCobounded_le hbd2
    rw [hharm] at hmono
    exact top_le_iff.mp hmono
  exact measure_metricRecurrenceSet_eq_one_of_ahlfors
    measurePreserving_betaMapI_middleThirdCantorMeasure (by norm_num) ⟨by norm_num, by norm_num⟩
    hasL1BVCorrelationDecay_middleThirdCantorMeasure isAhlforsRegular_middleThirdCantorMeasure
    isPiecewiseLipschitz_unitInterval_symm isPiecewiseMonotone_unitInterval_symm
    ae_unitInterval_symm_mem_support_middleThirdCantorMeasure (fun _ ↦ by positivity) hdiv

end CantorExamples

end Papers.arxiv_2301_04736
