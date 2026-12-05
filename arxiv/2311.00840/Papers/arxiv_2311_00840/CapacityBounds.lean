module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2311_00840.Capacity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Update Factor Bounds and Capacity Continuity (Appendix A)

Formalizes the Bayesian factor API (`dFactor`), Lemma `lem:logdbounds`, and Lemma
`lem:capacityepsprime` from Appendix A of Lucas Gretta and Eric Price, *Sharp Noisy Binary Search
with Monotonic Probabilities* (`arXiv:2311.00840`).

## Main results

* `dFactor_pos`, `dFactor_weighted_sum_eq_one`, `dFactor_ordering`: positivity, normalization,
  and strict monotonicity ordering of `d_{0,0}, d_{0,1}, d_{1,0}, d_{1,1}`.
* `logb_d00_ge`, `logb_inv_d01_ge`, `logb_inv_d10_ge`, `logb_d11_ge`: Lemma `lem:logdbounds`.
* `logb_d10_sub_logb_d00_le`, `logb_d01_sub_logb_d11_le`: step range bounds.
* `bacCapacity_scale_ge`, `bacCapacity_scale_ge_two_ninths`, `bacCapacity_scale_tendsto`:
  quantitative and asymptotic forms of Lemma `lem:capacityepsprime`.
-/

public section

namespace Papers.arxiv_2311_00840

private theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

private theorem log_two_ne_zero' : Real.log 2 ≠ 0 := log_two_pos'.ne'

private theorem log_one_sub_div_one_add_half_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -3 * Real.log 2 * x ≤ Real.log ((1 - x) / (1 + x / 2)) := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) - Real.log (1 + t / 2) + 3 * Real.log 2 * t
  let g' : ℝ → ℝ := fun t => -1 / (1 - t) - (1 / 2) / (1 + t / 2) + 3 * Real.log 2
  let g'' : ℝ → ℝ := fun t => -1 / (1 - t) ^ 2 + (1 / 4) / (1 + t / 2) ^ 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h2t : 0 < 1 + t / 2 := by linarith [ht.1]
    have hsub1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · funext s; rfl
      · ring
    have d1 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv] using hsub1.log h1t.ne'
    have hlin2 : HasDerivAt (fun s : ℝ => 1 + s / 2) (1 / 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const 2) using 1
      · funext s; rfl
      · ring
    have d2 : HasDerivAt (fun s => Real.log (1 + s / 2)) ((1 / 2) / (1 + t / 2)) t := by
      simpa [div_eq_mul_inv] using hlin2.log h2t.ne'
    have d3 : HasDerivAt (fun s => 3 * Real.log 2 * s) (3 * Real.log 2) t := by
      simpa using (hasDerivAt_id t).const_mul (3 * Real.log 2)
    exact (d1.sub d2).add d3
  have hg'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g' (g'' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h2t : 0 < 1 + t / 2 := by linarith [ht.1]
    have hsub1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · funext s; rfl
      · ring
    have d1 : HasDerivAt (fun s => -1 / (1 - s)) (-1 / (1 - t) ^ 2) t := by
      convert (hsub1.inv h1t.ne').const_mul (-1 : ℝ) using 1
      · funext s; simp [Pi.inv_apply]; ring
      · field_simp [h1t.ne']
    have hlin2 : HasDerivAt (fun s : ℝ => 1 + s / 2) (1 / 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const 2) using 1
      · funext s; rfl
      · ring
    have d2 : HasDerivAt (fun s => (1 / 2) / (1 + s / 2)) (-(1 / 4) / (1 + t / 2) ^ 2) t := by
      convert (hlin2.inv h2t.ne').const_mul (1 / 2 : ℝ) using 1
      · funext s; simp [Pi.inv_apply]; ring
      · field_simp [h2t.ne']; ring
    convert (d1.sub d2).add (hasDerivAt_const t (3 * Real.log 2)) using 1
    simp only [g'']; ring
  have hg_conc : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1 / 2))
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hg'_deriv t (interior_subset ht)).hasDerivWithinAt) <| by
        intro t ht
        have htI := interior_subset ht
        simp only [g'']
        have h1t : 0 < (1 - t) ^ 2 := pow_pos (by linarith [htI.2]) 2
        have h2t : 0 < (1 + t / 2) ^ 2 := pow_pos (by linarith [htI.1]) 2
        rw [neg_div, neg_add_le_iff_le_add, add_zero, div_le_div_iff₀ h2t h1t]
        nlinarith [htI.1, htI.2]
  have hg0 : g 0 = 0 := by simp [g]
  have hg_half : 0 ≤ g (1 / 2) := by
    simp only [g]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h2 : (1 : ℝ) + (1 / 2) / 2 = 5 / 4 := by norm_num
    rw [h1, h2]
    have h32 : 0 < Real.log (32 / 25 : ℝ) := Real.log_pos (by norm_num)
    have hid : 2 * (Real.log (1 / 2) - Real.log (5 / 4) + 3 * Real.log 2 * (1 / 2)) =
        Real.log (32 / 25 : ℝ) := by
      have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hlog54 : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
      have hlog32 : Real.log (32 / 25 : ℝ) = 5 * Real.log 2 - 2 * Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (32 : ℝ) = 2 ^ 5 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [hlog12, hlog54, hlog32]; ring
    linarith
  have hgx : 0 ≤ g x := by
    have hmem := hg_conc.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
    have hpt : (1 - 2 * x) * (0 : ℝ) + (2 * x) * (1 / 2 : ℝ) = x := by ring
    simp only [smul_eq_mul, hpt] at hmem
    nlinarith
  rw [Real.log_div (by linarith) (by linarith)]
  dsimp only [g] at hgx
  linarith

/-- Positivity of the two denominators appearing in `dFactor`. -/
private theorem dFactor_denoms_pos {τ ε : ℝ} (hε0 : 0 < ε) :
    0 < 1 - τ - (2 * bacOptQ τ ε - 1) * ε ∧ 0 < τ + (2 * bacOptQ τ ε - 1) * ε := by
  have hz : 0 < bacZ τ ε := bacZ_pos τ ε
  constructor
  · rw [one_sub_tau_sub_two_mul_bacOptQ_sub_one_mul_eps hε0]; positivity
  · rw [tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div hε0]; positivity

/-- Positivity of all four Bayesian update factors `d_{flip, isRight}`. -/
theorem dFactor_pos {τ ε : ℝ} (hε0 : 0 < ε) (hεl : ε < τ) (hεr : ε < 1 - τ)
    (flip isRight : Bool) :
    0 < dFactor τ ε flip isRight := by
  obtain ⟨hd0, hd1⟩ := dFactor_denoms_pos (τ := τ) hε0
  cases flip <;> cases isRight
  · exact div_pos (by linarith) hd0
  · exact div_pos (by linarith) hd0
  · exact div_pos (by linarith) hd1
  · exact div_pos (by linarith) hd1

/-- Exact Bayesian normalization: `q · d_{flip, 0} + (1 - q) · d_{flip, 1} = 1`. -/
theorem dFactor_weighted_sum_eq_one {τ ε : ℝ} (hε0 : 0 < ε) (flip : Bool) :
    bacOptQ τ ε * dFactor τ ε flip false + (1 - bacOptQ τ ε) * dFactor τ ε flip true = 1 := by
  obtain ⟨hd0, hd1⟩ := dFactor_denoms_pos (τ := τ) hε0
  cases flip
  · simp only [dFactor_false_false, dFactor_false_true]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd0.ne']
    ring
  · simp only [dFactor_true_false, dFactor_true_true]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hd1.ne']
    ring

/-- Ordering of `dFactor`: `d_{0, 0} < 1 < d_{0, 1}` and `d_{1, 1} < 1 < d_{1, 0}`. -/
theorem dFactor_ordering {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) :
    dFactor τ ε false false < 1 ∧ 1 < dFactor τ ε false true ∧
      dFactor τ ε true true < 1 ∧ 1 < dFactor τ ε true false := by
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 hεl hεr
  obtain ⟨hd0, hd1⟩ := dFactor_denoms_pos (τ := τ) hε0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dFactor_false_false, div_lt_one hd0]; nlinarith [hq.2]
  · rw [dFactor_false_true, one_lt_div hd0]; nlinarith [hq.1]
  · rw [dFactor_true_true, div_lt_one hd1]; nlinarith [hq.1]
  · rw [dFactor_true_false, one_lt_div hd1]; nlinarith [hq.2]

private theorem logb_ge_of_ratio_ge {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hy : (1 - x) / (1 + x / 2) ≤ y) :
    -3 * x ≤ Real.logb 2 y := by
  have hlow := log_one_sub_div_one_add_half_ge hx0 hx1
  have hpos : 0 < (1 - x) / (1 + x / 2) := div_pos (by linarith) (by linarith)
  rw [Real.logb, le_div_iff₀ log_two_pos']
  calc -3 * x * Real.log 2 = -3 * Real.log 2 * x := by ring
    _ ≤ Real.log ((1 - x) / (1 + x / 2)) := hlow
    _ ≤ Real.log y := Real.log_le_log hpos hy

/-- Lemma `lem:logdbounds` (part 1): `lg d_{0, 0} ≥ -3ε / (1 - τ)`. -/
theorem logb_d00_ge {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    -3 * ε / (1 - τ) ≤ Real.logb 2 (dFactor τ ε false false) := by
  have h2q := abs_le.1 (abs_two_mul_bacOptQ_sub_one_le_half hτ0 hτ1 hε0 hε)
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hx0 : 0 ≤ ε / (1 - τ) := by positivity
  have hx1 : ε / (1 - τ) ≤ 1 / 2 := (div_le_iff₀ h1τ).2 (by linarith)
  have hden : 0 < 1 - τ - (2 * bacOptQ τ ε - 1) * ε := by
    rw [one_sub_tau_sub_two_mul_bacOptQ_sub_one_mul_eps hε0]
    have := bacZ_pos τ ε; positivity
  have hratio : (1 - ε / (1 - τ)) / (1 + (ε / (1 - τ)) / 2) ≤ dFactor τ ε false false := by
    rw [dFactor_false_false, show (1 - ε / (1 - τ)) / (1 + (ε / (1 - τ)) / 2) =
      (1 - τ - ε) / (1 - τ + ε / 2) by field_simp [h1τ.ne']]
    exact div_le_div_of_nonneg_left (by linarith) hden (by nlinarith [h2q.1])
  have hres := logb_ge_of_ratio_ge hx0 hx1 hratio
  linarith [show -3 * ε / (1 - τ) = -3 * (ε / (1 - τ)) by ring]

/-- Lemma `lem:logdbounds` (part 2): `lg (1 / d_{0, 1}) ≥ -3ε / (1 - τ)`. -/
theorem logb_inv_d01_ge {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    -3 * ε / (1 - τ) ≤ Real.logb 2 (1 / dFactor τ ε false true) := by
  have h2q := abs_le.1 (abs_two_mul_bacOptQ_sub_one_le_half hτ0 hτ1 hε0 hε)
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hx0 : 0 ≤ ε / (1 - τ) := by positivity
  have hx1 : ε / (1 - τ) ≤ 1 / 2 := (div_le_iff₀ h1τ).2 (by linarith)
  have hratio : (1 - ε / (1 - τ)) / (1 + (ε / (1 - τ)) / 2) ≤ 1 / dFactor τ ε false true := by
    rw [dFactor_false_true, one_div_div]
    have hstep1 : (1 - ε / (1 - τ)) / (1 + (ε / (1 - τ)) / 2) ≤
        (1 - (ε / (1 - τ)) / 2) / (1 + ε / (1 - τ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    refine hstep1.trans ?_
    rw [show (1 - (ε / (1 - τ)) / 2) / (1 + ε / (1 - τ)) =
      (1 - τ - ε / 2) / (1 - τ + ε) by field_simp [h1τ.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith [h2q.2]) (by linarith)
  have hres := logb_ge_of_ratio_ge hx0 hx1 hratio
  linarith [show -3 * ε / (1 - τ) = -3 * (ε / (1 - τ)) by ring]

/-- Lemma `lem:logdbounds` (part 3): `lg (1 / d_{1, 0}) ≥ -3ε / τ`. -/
theorem logb_inv_d10_ge {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    -3 * ε / τ ≤ Real.logb 2 (1 / dFactor τ ε true false) := by
  have h2q := abs_le.1 (abs_two_mul_bacOptQ_sub_one_le_half hτ0 hτ1 hε0 hε)
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hx0 : 0 ≤ ε / τ := by positivity
  have hx1 : ε / τ ≤ 1 / 2 := (div_le_iff₀ hτ0).2 (by linarith)
  have hratio : (1 - ε / τ) / (1 + (ε / τ) / 2) ≤ 1 / dFactor τ ε true false := by
    rw [dFactor_true_false, one_div_div]
    have hstep1 : (1 - ε / τ) / (1 + (ε / τ) / 2) ≤ (1 - (ε / τ) / 2) / (1 + ε / τ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    refine hstep1.trans ?_
    rw [show (1 - (ε / τ) / 2) / (1 + ε / τ) = (τ - ε / 2) / (τ + ε) by field_simp [hτ0.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith [h2q.1]) (by linarith)
  have hres := logb_ge_of_ratio_ge hx0 hx1 hratio
  linarith [show -3 * ε / τ = -3 * (ε / τ) by ring]

/-- Lemma `lem:logdbounds` (part 4): `lg d_{1, 1} ≥ -3ε / τ`. -/
theorem logb_d11_ge {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    -3 * ε / τ ≤ Real.logb 2 (dFactor τ ε true true) := by
  have h2q := abs_le.1 (abs_two_mul_bacOptQ_sub_one_le_half hτ0 hτ1 hε0 hε)
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hx0 : 0 ≤ ε / τ := by positivity
  have hx1 : ε / τ ≤ 1 / 2 := (div_le_iff₀ hτ0).2 (by linarith)
  have hden : 0 < τ + (2 * bacOptQ τ ε - 1) * ε := by
    rw [tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div hε0]
    have := bacZ_pos τ ε; positivity
  have hratio : (1 - ε / τ) / (1 + (ε / τ) / 2) ≤ dFactor τ ε true true := by
    rw [dFactor_true_true, show (1 - ε / τ) / (1 + (ε / τ) / 2) =
      (τ - ε) / (τ + ε / 2) by field_simp [hτ0.ne']]
    exact div_le_div_of_nonneg_left (by linarith) hden (by nlinarith [h2q.2])
  have hres := logb_ge_of_ratio_ge hx0 hx1 hratio
  linarith [show -3 * ε / τ = -3 * (ε / τ) by ring]

/-- Range bound `lg d_{1, 0} - lg d_{0, 0} ≤ 3ε / (τ(1 - τ))`. -/
theorem logb_d10_sub_logb_d00_le {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    Real.logb 2 (dFactor τ ε true false) - Real.logb 2 (dFactor τ ε false false) ≤
      3 * ε / (τ * (1 - τ)) := by
  have h1 := logb_d00_ge hτ0 hτ1 hε0 hε
  have h2 := logb_inv_d10_ge hτ0 hτ1 hε0 hε
  rw [one_div, Real.logb_inv] at h2
  have hsum : 3 * ε / τ + 3 * ε / (1 - τ) = 3 * ε / (τ * (1 - τ)) := by
    field_simp [hτ0.ne', (sub_pos.2 hτ1).ne']; ring
  linarith [show -3 * ε / τ = -(3 * ε / τ) by ring,
    show -3 * ε / (1 - τ) = -(3 * ε / (1 - τ)) by ring]

/-- Range bound `lg d_{0, 1} - lg d_{1, 1} ≤ 3ε / (τ(1 - τ))`. -/
theorem logb_d01_sub_logb_d11_le {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    Real.logb 2 (dFactor τ ε false true) - Real.logb 2 (dFactor τ ε true true) ≤
      3 * ε / (τ * (1 - τ)) := by
  have h1 := logb_d11_ge hτ0 hτ1 hε0 hε
  have h2 := logb_inv_d01_ge hτ0 hτ1 hε0 hε
  rw [one_div, Real.logb_inv] at h2
  have hsum : 3 * ε / τ + 3 * ε / (1 - τ) = 3 * ε / (τ * (1 - τ)) := by
    field_simp [hτ0.ne', (sub_pos.2 hτ1).ne']; ring
  linarith [show -3 * ε / τ = -(3 * ε / τ) by ring,
    show -3 * ε / (1 - τ) = -(3 * ε / (1 - τ)) by ring]

/-! ### Lemma `lem:capacityepsprime` (Appendix A) -/

private theorem binaryKL_nonneg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have h1 : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 : Real.log ((1 - q) / (1 - p)) ≤ (1 - q) / (1 - p) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hq1) (sub_pos.2 hp1))
  rw [show Real.log (p / q) = -Real.log (q / p) by rw [← Real.log_inv, inv_div],
    show Real.log ((1 - p) / (1 - q)) = -Real.log ((1 - q) / (1 - p)) by
      rw [← Real.log_inv, inv_div]]
  have hm1 := mul_le_mul_of_nonneg_left h1 hp0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hp1).le
  have hc1 : p * (q / p - 1) = q - p := by field_simp [hp0.ne']
  have hc2 : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by
    field_simp [(sub_pos.2 hp1).ne']; ring
  linarith

private theorem binaryKL_le_of_between_left {p r₁ r₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr1 : 0 < r₁) (hr12 : r₁ ≤ r₂) (hr2p : r₂ ≤ p) :
    p * Real.log (p / r₂) + (1 - p) * Real.log ((1 - p) / (1 - r₂)) ≤
      p * Real.log (p / r₁) + (1 - p) * Real.log ((1 - p) / (1 - r₁)) := by
  let f : ℝ → ℝ := fun r => p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r))
  have hf_deriv : ∀ r ∈ Set.Icc r₁ r₂, HasDerivAt f ((r - p) / (r * (1 - r))) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr1 hr.1
    have h1r : 0 < 1 - r := by linarith [hr.2]
    have h1 : HasDerivAt (fun s => p * (Real.log p - Real.log s)) (-p / r) r := by
      convert ((hasDerivAt_const r (Real.log p)).sub (Real.hasDerivAt_log hr0.ne')).const_mul p
        using 1
      ring
    have h2 : HasDerivAt (fun s => (1 - p) * (Real.log (1 - p) - Real.log (1 - s)))
        ((1 - p) / (1 - r)) r := by
      have hsub1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := by
        convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) using 1
        · funext s; rfl
        · ring
      have hl : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - r)) r := by
        simpa [div_eq_mul_inv] using hsub1.log h1r.ne'
      convert ((hasDerivAt_const r (Real.log (1 - p))).sub hl).const_mul (1 - p) using 1
      ring
    have hfeq : f =ᶠ[nhds r] fun s =>
        p * (Real.log p - Real.log s) + (1 - p) * (Real.log (1 - p) - Real.log (1 - s)) := by
      filter_upwards [Ioo_mem_nhds hr0 (by linarith : r < 1)] with s hs
      simp only [f, Real.log_div hp0.ne' hs.1.ne',
        Real.log_div (sub_pos.2 hp1).ne' (sub_pos.2 hs.2).ne']
    convert (h1.add h2).congr_of_eventuallyEq hfeq using 1
    field_simp [hr0.ne', h1r.ne']; ring
  have hanti : AntitoneOn f (Set.Icc r₁ r₂) := antitoneOn_of_deriv_nonpos (convex_Icc r₁ r₂)
    (fun r hr => (hf_deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hf_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt) <| by
      intro r hr
      have hrI := interior_subset hr
      rw [(hf_deriv r hrI).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [hrI.2])
        (mul_nonneg (by linarith [hrI.1]) (by linarith [hrI.2]))
  exact hanti ⟨le_rfl, hr12⟩ ⟨hr12, le_rfl⟩ hr12

private theorem crossKL_le_kl {p q r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    p * Real.log (q / r) + (1 - p) * Real.log ((1 - q) / (1 - r)) ≤
      p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r)) := by
  have hkl := binaryKL_nonneg hp0 hp1 hq0 hq1
  have ha : Real.log (p / r) - Real.log (q / r) = Real.log (p / q) := by
    rw [Real.log_div hp0.ne' hr0.ne', Real.log_div hq0.ne' hr0.ne', Real.log_div hp0.ne' hq0.ne']
    ring
  have hb : Real.log ((1 - p) / (1 - r)) - Real.log ((1 - q) / (1 - r)) =
      Real.log ((1 - p) / (1 - q)) := by
    rw [Real.log_div (sub_pos.2 hp1).ne' (sub_pos.2 hr1).ne',
      Real.log_div (sub_pos.2 hq1).ne' (sub_pos.2 hr1).ne',
      Real.log_div (sub_pos.2 hp1).ne' (sub_pos.2 hq1).ne']
    ring
  have hdiff : (p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r))) -
      (p * Real.log (q / r) + (1 - p) * Real.log ((1 - q) / (1 - r))) =
    p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    calc _ = p * (Real.log (p / r) - Real.log (q / r)) +
        (1 - p) * (Real.log ((1 - p) / (1 - r)) - Real.log ((1 - q) / (1 - r))) := by ring
      _ = _ := by rw [ha, hb]
  linarith

/-- Elementary upper bound `Real.log 2 < 5 / 6`. -/
theorem log_two_lt_five_sixths : Real.log 2 < 5 / 6 := by
  have hstep : (23 / 18 : ℝ) ≤ Real.exp (5 / 18) := by
    linarith [Real.add_one_le_exp (5 / 18 : ℝ)]
  have hpow : (2 : ℝ) < Real.exp (5 / 6) := by
    have h1 : (2 : ℝ) < (23 / 18 : ℝ) ^ 3 := by norm_num
    have h2 : (23 / 18 : ℝ) ^ 3 ≤ Real.exp (5 / 18) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hstep 3
    have h3 : Real.exp (5 / 18) ^ 3 = Real.exp (5 / 6) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  rw [← Real.log_exp (5 / 6)]
  exact Real.log_lt_log two_pos hpow

private theorem three_eps_sq_div_le_five_cap {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    3 * ε ^ 2 / (τ * (1 - τ)) ≤ 5 * bacCapacity τ ε := by
  have hcaplo := bacCapacity_lower_bound hτ0 hτ1 hε0 hε
  have hlog2 : Real.log 2 < 5 / 6 := log_two_lt_five_sixths
  have hpos : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.2 hτ1)
  have hmul : 6 * Real.log 2 * (ε ^ 2 / (2 * Real.log 2 * τ * (1 - τ))) =
      3 * ε ^ 2 / (τ * (1 - τ)) := by
    field_simp [log_two_ne_zero', hpos.ne']; ring
  have hle1 : 3 * ε ^ 2 / (τ * (1 - τ)) ≤ 6 * Real.log 2 * bacCapacity τ ε := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hcaplo (by positivity)
  have hcap_pos := bacCapacity_pos hτ0 hτ1 hε0 hε
  nlinarith

/-- Quantitative Lemma `lem:capacityepsprime`: for `0 < α ≤ 1` and
`0 < ε ≤ min(τ, 1 - τ) / 2`, `(1 - 5 * (1 - α)) * C_{τ, ε} ≤ C_{τ, αε}`. -/
theorem bacCapacity_scale_ge {τ ε α : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 - 5 * (1 - α)) * bacCapacity τ ε ≤ bacCapacity τ (α * ε) := by
  have hαε0 : 0 < α * ε := mul_pos hα0 hε0
  have hαε : α * ε ≤ min τ (1 - τ) / 2 := (mul_le_of_le_one_left hε0.le hα1).trans hε
  have hcap_pos : 0 < bacCapacity τ (α * ε) := bacCapacity_pos hτ0 hτ1 hαε0 hαε
  by_cases hhalf : α < 1 / 2
  · have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
    nlinarith
  · push Not at hhalf
    have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : ε ≤ (1 - τ) / 2 :=
      hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have hεl : ε < τ := by linarith
    have hεr : ε < 1 - τ := by linarith
    have hαεl : α * ε < τ := by nlinarith
    have hαεr : α * ε < 1 - τ := by nlinarith
    set pBar := τ + (2 * bacOptQ τ ε - 1) * ε
    set pBarA := τ + (2 * bacOptQ τ (α * ε) - 1) * (α * ε)
    have h2q := abs_le.1 (abs_two_mul_bacOptQ_sub_one_le_half hτ0 hτ1 hε0 hε)
    have hpBar_lo : τ - α * ε ≤ pBar := by nlinarith [h2q.1]
    have hpBar_hi : pBar ≤ τ + α * ε := by nlinarith [h2q.2]
    have hqA := bacOptQ_mem_Ioo hτ0 hτ1 hαε0 hαεl hαεr
    have hpBarA_lo : τ - α * ε < pBarA := by nlinarith [hqA.1]
    have hpBarA_hi : pBarA < τ + α * ε := by nlinarith [hqA.2]
    let L1 : ℝ := (τ + α * ε) * Real.logb 2 (dFactor τ ε true false) +
      (1 - τ - α * ε) * Real.logb 2 (dFactor τ ε false false)
    let L2 : ℝ := (τ - α * ε) * Real.logb 2 (dFactor τ ε true true) +
      (1 - τ + α * ε) * Real.logb 2 (dFactor τ ε false true)
    have hmin_le : min L1 L2 ≤ bacCapacity τ (α * ε) := by
      have h1pBar : 1 - τ - (2 * bacOptQ τ ε - 1) * ε = 1 - pBar := by dsimp [pBar]; ring
      have h1pBarA : 1 - τ - (2 * bacOptQ τ (α * ε) - 1) * (α * ε) = 1 - pBarA := by
        dsimp [pBarA]; ring
      by_cases hcmp : pBarA ≤ pBar
      · refine (min_le_left L1 L2).trans ?_
        have hL1 : L1 = ((τ + α * ε) * Real.log ((τ + ε) / pBar) +
            (1 - (τ + α * ε)) * Real.log ((1 - (τ + ε)) / (1 - pBar))) / Real.log 2 := by
          simp only [L1, dFactor_true_false, dFactor_false_false, Real.logb, h1pBar]
          have : 1 - τ - ε = 1 - (τ + ε) := by ring
          have : 1 - τ - α * ε = 1 - (τ + α * ε) := by ring
          rw [‹1 - τ - ε = _›, ‹1 - τ - α * ε = _›]; ring
        have hcapA : bacCapacity τ (α * ε) =
            ((τ + α * ε) * Real.log ((τ + α * ε) / pBarA) +
              (1 - (τ + α * ε)) * Real.log ((1 - (τ + α * ε)) / (1 - pBarA))) / Real.log 2 := by
          rw [bacCapacity_eq_kl_high hτ0 hαε0 hαεr]
          simp only [dFactor_true_false, dFactor_false_false, Real.logb, h1pBarA]
          have : 1 - τ - α * ε = 1 - (τ + α * ε) := by ring
          rw [this]; ring
        rw [hL1, hcapA]
        refine div_le_div_of_nonneg_right ?_ log_two_pos'.le
        exact (crossKL_le_kl (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith)).trans
          (binaryKL_le_of_between_left (by linarith) (by linarith) (by linarith) hcmp hpBar_hi)
      · push Not at hcmp
        refine (min_le_right L1 L2).trans ?_
        have hL2 : L2 = ((1 - (τ - α * ε)) * Real.log ((1 - (τ - ε)) / (1 - pBar)) +
            (1 - (1 - (τ - α * ε))) * Real.log ((1 - (1 - (τ - ε))) / (1 - (1 - pBar)))) /
              Real.log 2 := by
          simp only [L2, dFactor_true_true, dFactor_false_true, Real.logb, h1pBar]
          have h1s : 1 - (1 - (τ - α * ε)) = τ - α * ε := by ring
          have h2s : 1 - (1 - (τ - ε)) = τ - ε := by ring
          have h3s : 1 - (1 - pBar) = pBar := by ring
          have h4s : 1 - (τ - α * ε) = 1 - τ + α * ε := by ring
          have h5s : 1 - (τ - ε) = 1 - τ + ε := by ring
          rw [h1s, h2s, h3s, h4s, h5s]; ring
        have hcapA : bacCapacity τ (α * ε) =
            ((1 - (τ - α * ε)) * Real.log ((1 - (τ - α * ε)) / (1 - pBarA)) +
              (1 - (1 - (τ - α * ε))) *
                Real.log ((1 - (1 - (τ - α * ε))) / (1 - (1 - pBarA)))) / Real.log 2 := by
          rw [bacCapacity_eq_kl_low hτ1 hαε0 hαεl]
          simp only [dFactor_true_true, dFactor_false_true, Real.logb, h1pBarA]
          have h1s : 1 - (1 - (τ - α * ε)) = τ - α * ε := by ring
          have h3s : 1 - (1 - pBarA) = pBarA := by ring
          have h4s : 1 - (τ - α * ε) = 1 - τ + α * ε := by ring
          rw [h1s, h3s, h4s]; ring
        rw [hL2, hcapA]
        refine div_le_div_of_nonneg_right ?_ log_two_pos'.le
        exact (crossKL_le_kl (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith)).trans
          (binaryKL_le_of_between_left (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith))
    have hfive := three_eps_sq_div_le_five_cap hτ0 hτ1 hε0 hε
    have hgap1 : bacCapacity τ ε - L1 ≤ 5 * (1 - α) * bacCapacity τ ε := by
      have hdiff : bacCapacity τ ε - L1 =
          (1 - α) * ε * (Real.logb 2 (dFactor τ ε true false) -
            Real.logb 2 (dFactor τ ε false false)) := by
        rw [bacCapacity_eq_kl_high hτ0 hε0 hεr]; dsimp only [L1]; ring
      rw [hdiff]
      have hstep := mul_le_mul_of_nonneg_left (logb_d10_sub_logb_d00_le hτ0 hτ1 hε0 hε)
        (by nlinarith : 0 ≤ (1 - α) * ε)
      nlinarith [show (1 - α) * ε * (3 * ε / (τ * (1 - τ))) =
        (1 - α) * (3 * ε ^ 2 / (τ * (1 - τ))) by ring]
    have hgap2 : bacCapacity τ ε - L2 ≤ 5 * (1 - α) * bacCapacity τ ε := by
      have hdiff : bacCapacity τ ε - L2 =
          (1 - α) * ε * (Real.logb 2 (dFactor τ ε false true) -
            Real.logb 2 (dFactor τ ε true true)) := by
        rw [bacCapacity_eq_kl_low hτ1 hε0 hεl]; dsimp only [L2]; ring
      rw [hdiff]
      have hstep := mul_le_mul_of_nonneg_left (logb_d01_sub_logb_d11_le hτ0 hτ1 hε0 hε)
        (by nlinarith : 0 ≤ (1 - α) * ε)
      nlinarith [show (1 - α) * ε * (3 * ε / (τ * (1 - τ))) =
        (1 - α) * (3 * ε ^ 2 / (τ * (1 - τ))) by ring]
    have hgap : bacCapacity τ ε - min L1 L2 ≤ 5 * (1 - α) * bacCapacity τ ε := by
      rcases min_cases L1 L2 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> assumption
    linarith

/-- Uniform constant-factor capacity bound for `α ∈ [2 / 3, 1]`:
`(2 / 9) * C_{τ, ε} ≤ C_{τ, αε}`. -/
theorem bacCapacity_scale_ge_two_ninths {τ ε α : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) (hα0 : 2 / 3 ≤ α) (hα1 : α ≤ 1) :
    (2 / 9 : ℝ) * bacCapacity τ ε ≤ bacCapacity τ (α * ε) := by
  have hlo := bacCapacity_lower_bound hτ0 hτ1 (mul_pos (by linarith) hε0)
    ((mul_le_of_le_one_left hε0.le hα1).trans hε)
  have hhi := bacCapacity_upper_bound hτ0 hτ1 hε0 hε
  have hden : 0 < Real.log 2 * τ * (1 - τ) :=
    mul_pos (mul_pos log_two_pos' hτ0) (sub_pos.2 hτ1)
  have hsq : (4 / 9 : ℝ) ≤ α ^ 2 := by nlinarith
  calc (2 / 9 : ℝ) * bacCapacity τ ε
      ≤ (2 / 9 : ℝ) * (ε ^ 2 / (Real.log 2 * τ * (1 - τ))) :=
        mul_le_mul_of_nonneg_left hhi (by norm_num)
    _ ≤ (α ^ 2 / 2) * (ε ^ 2 / (Real.log 2 * τ * (1 - τ))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (α * ε) ^ 2 / (2 * Real.log 2 * τ * (1 - τ)) := by field_simp [hden.ne']
    _ ≤ bacCapacity τ (α * ε) := hlo

/-- Asymptotic form of Lemma `lem:capacityepsprime`: for any sequence `α_k → 1` with `0 < α_k ≤ 1`,
`C_{τ, α_k ε} / C_{τ, ε} → 1`. -/
theorem bacCapacity_scale_tendsto {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) {α : ℕ → ℝ} (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1)
    (hαlim : Filter.Tendsto α Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k => bacCapacity τ (α k * ε) / bacCapacity τ ε)
      Filter.atTop (nhds 1) := by
  have hcpos : 0 < bacCapacity τ ε := bacCapacity_pos hτ0 hτ1 hε0 hε
  have hlo : Filter.Tendsto (fun k => 1 - 5 * (1 - α k)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun k => 1 - α k) Filter.atTop (nhds (1 - 1)) :=
      tendsto_const_nhds.sub hαlim
    have hmul := (tendsto_const_nhds (x := (5 : ℝ))).mul hsub
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro k
    rw [le_div_iff₀ hcpos]
    exact bacCapacity_scale_ge hτ0 hτ1 hε0 hε (hα0 k) (hα1 k)
  · intro k
    rw [div_le_one hcpos]
    have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : ε ≤ (1 - τ) / 2 :=
      hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have hαε0 : 0 < α k * ε := mul_pos (hα0 k) hε0
    have hεl : ε < τ := by linarith
    have hεr : ε < 1 - τ := by linarith
    have hαεl : α k * ε < τ := by nlinarith [hα1 k]
    have hαεr : α k * ε < 1 - τ := by nlinarith [hα1 k]
    set qA := bacOptQ τ (α k * ε)
    have hqA := bacOptQ_mem_Ioo hτ0 hτ1 hαε0 hαεl hαεr
    set qEff : ℝ := ((1 - qA) * (1 - α k) + qA * (1 + α k)) / 2
    have hqEff0 : 0 ≤ qEff := by dsimp only [qEff]; nlinarith [hqA.1, hqA.2, hα0 k, hα1 k]
    have hqEff1 : qEff ≤ 1 := by dsimp only [qEff]; nlinarith [hqA.1, hqA.2, hα0 k, hα1 k]
    have hlo_mem : τ - ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hhi_mem : τ + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hconv1 : Real.binEntropy (τ - α k * ε) ≥
        ((1 + α k) / 2) * Real.binEntropy (τ - ε) + ((1 - α k) / 2) * Real.binEntropy (τ + ε) := by
      have h := Real.strictConcave_binEntropy.concaveOn.2 hlo_mem hhi_mem
        (show 0 ≤ (1 + α k) / 2 by linarith [hα0 k])
        (show 0 ≤ (1 - α k) / 2 by linarith [hα1 k]) (by ring)
      have hpt : (1 + α k) / 2 * (τ - ε) + (1 - α k) / 2 * (τ + ε) = τ - α k * ε := by ring
      simpa only [smul_eq_mul, hpt] using h
    have hconv2 : Real.binEntropy (τ + α k * ε) ≥
        ((1 - α k) / 2) * Real.binEntropy (τ - ε) + ((1 + α k) / 2) * Real.binEntropy (τ + ε) := by
      have h := Real.strictConcave_binEntropy.concaveOn.2 hlo_mem hhi_mem
        (show 0 ≤ (1 - α k) / 2 by linarith [hα1 k])
        (show 0 ≤ (1 + α k) / 2 by linarith [hα0 k]) (by ring)
      have hpt : (1 - α k) / 2 * (τ - ε) + (1 + α k) / 2 * (τ + ε) = τ + α k * ε := by ring
      simpa only [smul_eq_mul, hpt] using h
    have hmi_le : bacMutualInfo τ (α k * ε) qA ≤ bacMutualInfo τ ε qEff := by
      rw [← mul_le_mul_iff_left₀ log_two_pos', bacMutualInfo_mul_log_two, bacMutualInfo_mul_log_two]
      have hmean : (1 - qEff) * (τ - ε) + qEff * (τ + ε) =
          (1 - qA) * (τ - α k * ε) + qA * (τ + α k * ε) := by dsimp only [qEff]; ring
      rw [hmean]
      have h1e : 1 - qEff = (1 - qA) * ((1 + α k) / 2) + qA * ((1 - α k) / 2) := by
        dsimp only [qEff]; ring
      have h2e : qEff = (1 - qA) * ((1 - α k) / 2) + qA * ((1 + α k) / 2) := by
        dsimp only [qEff]; ring
      rw [h1e, h2e]
      nlinarith [hqA.1, hqA.2]
    rw [← bacMutualInfo_eq_bacCapacity hαε0]
    exact hmi_le.trans (bacMutualInfo_le_bacCapacity hτ0 hτ1 hε0 hεl hεr hqEff0 hqEff1)

end Papers.arxiv_2311_00840
