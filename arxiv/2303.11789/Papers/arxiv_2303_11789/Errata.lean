module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2303_11789.RKHSDefs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Genuine-Carrier Counterexamples for Un-Repaired Claims (`arXiv:2303.11789v12`)
Genuine-carrier counterexamples for the un-repaired `Condition3` claims in `arXiv:2303.11789v12`
documented in `Papers/arxiv_2303_11789/README.md` (`## Formalization Notes`) on
`NullMeasurableSpace`, `Measure.completion`, `SimpleGraph.Connected`, and `RKHS.OfKernel`. -/

public section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal
namespace Papers.arxiv_2303_11789

/-! ### 1. Section 5 numerical simulation gains (`Condition3Unabs` vs `Condition3`) -/

private noncomputable abbrev unitIcc : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
private abbrev Ω₀ : Type := NullMeasurableSpace ℝ unitIcc
private noncomputable abbrev P₀ : Measure Ω₀ := unitIcc.completion
private lemma isProb_unitIcc : IsProbabilityMeasure unitIcc := ⟨by simp [unitIcc, Real.volume_Icc]⟩
private local instance instIsProbP₀ : IsProbabilityMeasure P₀ := ⟨isProb_unitIcc.1⟩
private local instance instInhabitedΩ₀ : Inhabited Ω₀ := ⟨(0 : ℝ)⟩
private lemma isClosed_singleton_strongOp {Y Z : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T₀ : Y →L[ℝ] Z) :
    @IsClosed (Y →L[ℝ] Z) (strongOpTopology Y Z) {T₀} := by
  rw [show ({T₀} : Set (Y →L[ℝ] Z)) = ⋂ y : Y, (fun S : Y →L[ℝ] Z ↦ S y) ⁻¹' {T₀ y} by
    ext S; simp [ContinuousLinearMap.ext_iff]]
  exact @isClosed_iInter _ _ (strongOpTopology Y Z) _ fun y ↦ @IsClosed.preimage (Y →L[ℝ] Z) Z
    (strongOpTopology Y Z) inferInstance _ (continuous_eval_strongOp y) _ isClosed_singleton

/-- **Section 5 Gaussian-experiment gains (`ZLCL-arXiv-2026-3-30.tex` L1389)**: the Section 5
simulation gains `a(k) = (k + 1)^(-3/5)`, `b(k) = (k + 1)^(-1)` satisfy `Condition1`,
`Condition2`, and un-absoluted `Condition3Unabs` (, L966–968), yet violate
repaired `Condition3`. -/
theorem section5_gains_satisfy_condition1_2_3Unabs_not_condition3 :
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(3 / 5 : ℝ))
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    Condition1 a b ∧ Condition2 a b ∧ Condition3Unabs a b ∧ ¬Condition3 a b := by
  intro a b; have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun _ ↦ by positivity
  have hsum : ∀ p : ℝ, p < -1 → Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p := fun _ hp ↦
    (Real.summable_nat_rpow.mpr hp).comp_injective (add_left_injective 1)
  refine ⟨condition1_iff.mpr ⟨fun k ↦ Real.rpow_pos_of_pos (hpos k) _,
      fun k ↦ inv_pos.mpr (hpos k), fun m _ hmn ↦ Real.rpow_le_rpow_of_nonpos (hpos m)
        (by exact_mod_cast Nat.add_le_add_right hmn 1) (by norm_num),
      fun m _ hmn ↦ inv_anti₀ (hpos m) (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩,
    condition2_iff.mpr ⟨(hsum (-(6 / 5 : ℝ)) (by norm_num)).congr fun k ↦ by
        dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k).le]; push_cast; norm_num,
      (hsum (-(2 : ℝ)) (by norm_num)).congr fun k ↦ by
        dsimp only [b]; rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hpos k).le]
        push_cast; norm_num⟩,
    condition3Unabs_iff.mpr ⟨by
      rw [show a = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 5 : ℝ)) by ext k; simp [a],
        summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 5 : ℝ))), Real.summable_nat_rpow]
      norm_num, 1, zero_lt_one, fun k ↦ ?_⟩, fun hC3 ↦ ?_⟩
  · rw [one_mul, max_le_iff]; set t : ℝ := (k : ℝ) + 1; have ht1 : 1 ≤ t := by simp [t]
    have hba : b k ≤ a k := by
      dsimp only [a, b]; rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    refine ⟨?_, by linarith [sq_nonneg (a k), sq_nonneg (b k)]⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-(3 / 5 : ℝ)))
      (fun x ↦ -(3 / 5 : ℝ) * x ^ (-(3 / 5 : ℝ) - 1)) (by linarith : t < t + 1)
      (fun _ hx ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hx.1]))).continuousAt.continuousWithinAt)
      (fun _ hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
    rw [show (t + 1) - t = 1 by ring, div_one] at hc_eq
    have hc1 : c ^ (-(3 / 5 : ℝ) - 1) ≤ t ^ (-(6 / 5 : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (hpos k) hc_mem.1.le (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
    have hsqA : a k ^ 2 = t ^ (-(6 / 5 : ℝ)) := by
      dsimp only [a, t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k).le]; norm_num
    have hsub : a k - a (k + 1) = (3 / 5 : ℝ) * c ^ (-(3 / 5 : ℝ) - 1) := by
      change t ^ (-(3 / 5 : ℝ)) - a (k + 1) = _
      rw [show a (k + 1) = (t + 1) ^ (-(3 / 5 : ℝ)) by simp [a, t, add_assoc]]; linarith
    linarith [Real.rpow_nonneg (hpos k).le (-(6 / 5 : ℝ)), sq_nonneg (b k)]
  · obtain ⟨_, C, hC, hbound⟩ := condition3_iff.mp hC3
    let m : ℕ := Nat.ceil (4 * C); let k : ℕ := (m + 2) ^ 5 - 1; set s : ℝ := (m : ℝ) + 2
    have hs1 : 1 ≤ s := by simp [s]; linarith
    have hk1 : (k : ℝ) + 1 = s ^ 5 := by
      simpa [s] using (show ((k + 1 : ℕ) : ℝ) = (((m + 2) ^ 5 : ℕ) : ℝ) by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow 5 (m + 2) (by omega)))
    have ha_val : a k = 1 / s ^ 3 := by
      dsimp only [a]; rw [hk1, ← Real.rpow_natCast s 5, ← Real.rpow_mul (by positivity),
        show ((5 : ℕ) : ℝ) * -(3 / 5 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    have hb_val : b k = 1 / s ^ 5 := by dsimp only [b]; rw [hk1, one_div]
    have habs : 1 / (2 * s ^ 3) ≤ |b k - a k| := by
      rw [ha_val, hb_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
        (by positivity) (pow_le_pow_right₀ hs1 (by omega)))), div_le_iff₀ (by positivity)]
      have h2sq : 2 / s ^ 2 ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < s ^ 2)).mpr
        (by nlinarith [show (2 : ℝ) ≤ s by simp [s]])
      linarith [show (1 / s ^ 3 - 1 / s ^ 5) * (2 * s ^ 3) = 2 - 2 / s ^ 2 by field_simp]
    have hrhs : a k ^ 2 + b k ^ 2 ≤ 2 / s ^ 6 := by
      rw [ha_val, hb_val, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 6 by rfl,
        show 5 * 2 = 10 by rfl, show (2 : ℝ) / s ^ 6 = 1 / s ^ 6 + 1 / s ^ 6 by ring]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < s ^ 6)
        (pow_le_pow_right₀ hs1 (by omega : 6 ≤ 10))]
    have hmul := mul_le_mul_of_nonneg_right (habs.trans (((le_max_right _ _).trans (hbound k)).trans
      (mul_le_mul_of_nonneg_left hrhs hC.le))) (by positivity : (0 : ℝ) ≤ 2 * s ^ 6)
    rw [show 1 / (2 * s ^ 3) * (2 * s ^ 6) = s ^ 3 by field_simp,
      show C * (2 / s ^ 6) * (2 * s ^ 6) = 4 * C by field_simp; ring] at hmul
    linarith [Nat.le_ceil (4 * C), pow_le_pow_right₀ hs1 (by omega : 1 ≤ 3), pow_one s]

/-- **Section 5 Laplace-experiment gains (`ZLCL-arXiv-2026-3-30.tex` L1395)**: the Section 5
Laplace-noise gains `a(k) = (k + 1)^(-4/5)`, `b(k) = (k + 1)^(-9/10)` satisfy `Condition1`,
`Condition2`, and un-absoluted `Condition3Unabs` (, L966–968), yet violate
repaired `Condition3`. -/
theorem section5_laplace_gains_satisfy_condition1_2_3Unabs_not_condition3 :
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(4 / 5 : ℝ))
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-(9 / 10 : ℝ))
    Condition1 a b ∧ Condition2 a b ∧ Condition3Unabs a b ∧ ¬Condition3 a b := by
  intro a b; have hpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun _ ↦ by positivity
  have hsum : ∀ p : ℝ, p < -1 → Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p := fun _ hp ↦
    (Real.summable_nat_rpow.mpr hp).comp_injective (add_left_injective 1)
  refine ⟨condition1_iff.mpr ⟨fun k ↦ Real.rpow_pos_of_pos (hpos k) _,
      fun k ↦ Real.rpow_pos_of_pos (hpos k) _,
      fun m _ hmn ↦ Real.rpow_le_rpow_of_nonpos (hpos m)
        (by exact_mod_cast Nat.add_le_add_right hmn 1) (by norm_num),
      fun m _ hmn ↦ Real.rpow_le_rpow_of_nonpos (hpos m)
        (by exact_mod_cast Nat.add_le_add_right hmn 1) (by norm_num)⟩,
    condition2_iff.mpr ⟨(hsum (-(8 / 5 : ℝ)) (by norm_num)).congr fun k ↦ by
        dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k).le]
        push_cast; norm_num,
      (hsum (-(9 / 5 : ℝ)) (by norm_num)).congr fun k ↦ by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k).le]
        push_cast; norm_num⟩,
    condition3Unabs_iff.mpr ⟨by
      rw [show a = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) by ext k; simp [a],
        summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(4 / 5 : ℝ))),
        Real.summable_nat_rpow]
      norm_num, 1, zero_lt_one, fun k ↦ ?_⟩, fun hC3 ↦ ?_⟩
  · rw [one_mul, max_le_iff]; set t : ℝ := (k : ℝ) + 1; have ht1 : 1 ≤ t := by simp [t]
    have hba : b k ≤ a k := by
      dsimp only [a, b]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    refine ⟨?_, by linarith [sq_nonneg (a k), sq_nonneg (b k)]⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (-(4 / 5 : ℝ)))
      (fun x ↦ -(4 / 5 : ℝ) * x ^ (-(4 / 5 : ℝ) - 1)) (by linarith : t < t + 1)
      (fun _ hx ↦ (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [hx.1]))).continuousAt.continuousWithinAt)
      (fun _ hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1])))
    rw [show (t + 1) - t = 1 by ring, div_one] at hc_eq
    have hc1 : c ^ (-(4 / 5 : ℝ) - 1) ≤ t ^ (-(8 / 5 : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (hpos k) hc_mem.1.le (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
    have hsqA : a k ^ 2 = t ^ (-(8 / 5 : ℝ)) := by
      dsimp only [a, t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k).le]; norm_num
    have hsub : a k - a (k + 1) = (4 / 5 : ℝ) * c ^ (-(4 / 5 : ℝ) - 1) := by
      change t ^ (-(4 / 5 : ℝ)) - a (k + 1) = _
      rw [show a (k + 1) = (t + 1) ^ (-(4 / 5 : ℝ)) by simp [a, t, add_assoc]]; linarith
    linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ t) (-(8 / 5 : ℝ)), sq_nonneg (b k)]
  · obtain ⟨_, C, hC, hbound⟩ := condition3_iff.mp hC3
    let m : ℕ := Nat.ceil (4 * C); let k : ℕ := (m + 2) ^ 10 - 1; set s : ℝ := (m : ℝ) + 2
    have hs1 : 1 ≤ s := by simp [s]; linarith
    have hk1 : (k : ℝ) + 1 = s ^ 10 := by
      simpa [s] using (show ((k + 1 : ℕ) : ℝ) = (((m + 2) ^ 10 : ℕ) : ℝ) by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow 10 (m + 2) (by omega)))
    have ha_val : a k = 1 / s ^ 8 := by
      dsimp only [a]; rw [hk1, ← Real.rpow_natCast s 10, ← Real.rpow_mul (by positivity),
        show ((10 : ℕ) : ℝ) * -(4 / 5 : ℝ) = -((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    have hb_val : b k = 1 / s ^ 9 := by
      dsimp only [b]; rw [hk1, ← Real.rpow_natCast s 10, ← Real.rpow_mul (by positivity),
        show ((10 : ℕ) : ℝ) * -(9 / 10 : ℝ) = -((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    have habs : 1 / (2 * s ^ 8) ≤ |b k - a k| := by
      rw [ha_val, hb_val, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
        (by positivity) (pow_le_pow_right₀ hs1 (by omega)))), div_le_iff₀ (by positivity)]
      have h2s : 2 / s ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < s)).mpr
        (by simp [s])
      linarith [show (1 / s ^ 8 - 1 / s ^ 9) * (2 * s ^ 8) = 2 - 2 / s by field_simp]
    have hrhs : a k ^ 2 + b k ^ 2 ≤ 2 / s ^ 16 := by
      rw [ha_val, hb_val, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul, show 8 * 2 = 16 by rfl,
        show 9 * 2 = 18 by rfl, show (2 : ℝ) / s ^ 16 = 1 / s ^ 16 + 1 / s ^ 16 by ring]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < s ^ 16)
        (pow_le_pow_right₀ hs1 (by omega : 16 ≤ 18))]
    have hmul := mul_le_mul_of_nonneg_right (habs.trans (((le_max_right _ _).trans (hbound k)).trans
      (mul_le_mul_of_nonneg_left hrhs hC.le))) (by positivity : (0 : ℝ) ≤ 2 * s ^ 16)
    rw [show 1 / (2 * s ^ 8) * (2 * s ^ 16) = s ^ 8 by field_simp,
      show C * (2 / s ^ 16) * (2 * s ^ 16) = 4 * C by field_simp; ring] at hmul
    linarith [Nat.le_ceil (4 * C), pow_le_pow_right₀ hs1 (by omega : 1 ≤ 8), pow_one s]

/-! ### 2. Un-absoluted Lemma D.6 and 2-node Section 3 & Section 4 disproofs -/

private noncomputable abbrev errataGainA (k : ℕ) : ℝ := 1 / (8 * ((k : ℝ) + 1))
private noncomputable abbrev errataGainB (k : ℕ) : ℝ := 1 / (16 * (2 : ℝ) ^ k)
private lemma nat_succ_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by induction k with
  | zero => norm_num
  | succ n ih => push_cast [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
private lemma errataGainB_le_half_errataGainA (k : ℕ) :
    errataGainB k ≤ (1 / 2 : ℝ) * errataGainA k := by
  rw [show (1 / 2 : ℝ) * errataGainA k = 1 / (16 * ((k : ℝ) + 1)) by
    dsimp only [errataGainA]; field_simp; ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [nat_succ_le_two_pow k])
private lemma errataGains_conditions : Condition1 errataGainA errataGainB ∧
    Condition2 errataGainA errataGainB ∧ Condition3Unabs errataGainA errataGainB := by
  refine ⟨condition1_iff.mpr ⟨fun _ ↦ by dsimp only [errataGainA]; positivity,
      fun _ ↦ by dsimp only [errataGainB]; positivity,
      fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_le (α := ℝ).mpr hmn]),
      fun _ _ hmn ↦ one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hmn) (by norm_num))⟩,
    condition2_iff.mpr ⟨(((Real.summable_nat_rpow.mpr
        (by norm_num : (-(2 : ℝ)) < -1)).comp_injective
        (add_left_injective 1)).mul_left (1 / 64 : ℝ)).congr fun k ↦ by
        dsimp only [Function.comp_apply, errataGainA]
        rw [Real.rpow_neg (by positivity), Real.rpow_two]; push_cast; field_simp; ring,
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
        (1 / 256 : ℝ)).congr fun k ↦ by
        simp only [errataGainB, one_div, mul_inv, inv_pow, mul_pow]
        rw [← pow_right_comm]; norm_num⟩,
    condition3Unabs_iff.mpr ⟨fun hsum ↦ by
      have h8 := hsum.mul_left 8
      rw [show (fun k : ℕ ↦ 8 * errataGainA k) = fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) by
          ext k; dsimp only [errataGainA]; rw [Real.rpow_neg_one]; push_cast; field_simp,
        summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))),
        Real.summable_nat_rpow] at h8
      linarith, 8, by norm_num, fun k ↦ max_le_iff.mpr ⟨?_, ?_⟩⟩⟩
  · have hdiff : errataGainA k - errataGainA (k + 1) ≤ 8 * errataGainA k ^ 2 := by
      dsimp only [errataGainA]; push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        show 8 * (1 / (8 * ((k : ℝ) + 1))) ^ 2 = 1 / (8 * ((k : ℝ) + 1) ^ 2) by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [sq_nonneg (errataGainB k)]
  · linarith [show 0 ≤ errataGainA k by dsimp only [errataGainA]; positivity,
      errataGainB_le_half_errataGainA k, sq_nonneg (errataGainA k), sq_nonneg (errataGainB k)]

/-- **Appendix D Lemma D.6 (`ZLCL-arXiv-2026-3-30.tex` L3529–3538, )**:
Lemma D.6 fails under un-absoluted `Condition3Unabs` (, L966–968) with
`a(k) = 1/(8(k+1))` and `b(k) = 1/(16·2^k)`. -/
theorem erratum_lemmaA11_unabs_counterexample :
    let a : ℕ → ℝ := fun k ↦ 1 / (8 * ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k ↦ 1 / (16 * (2 : ℝ) ^ k)
    Condition1 a b ∧ Condition2 a b ∧ Condition3Unabs a b ∧
      ¬∀ h : ℕ, 0 < h → ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ s ∈ Finset.Ico (i * h) ((i + 1) * h),
        ((1 / (h : ℝ)) * (∑ u ∈ Finset.Ico (i * h) ((i + 1) * h), b u) - a s) ^ 2 ≤
          C * (a i ^ 4 + b i ^ 4) := by
  intro a b; obtain ⟨hC1, hC2, hC3u⟩ := errataGains_conditions
  refine ⟨hC1, hC2, hC3u, fun hall ↦ ?_⟩; obtain ⟨C, hC, hbd⟩ := hall 1 Nat.one_pos
  let i : ℕ := Nat.ceil C; have hi_bd := hbd i i (by simp)
  rw [show Finset.Ico (i * 1) ((i + 1) * 1) = {i} by simp, Finset.sum_singleton, Nat.cast_one,
    div_one, one_mul] at hi_bd
  have hhalf := errataGainB_le_half_errataGainA i
  have ha_pos := (condition1_iff.mp hC1).1 i; have hb_pos := (condition1_iff.mp hC1).2.1 i
  have h4_up : a i ^ 4 + b i ^ 4 ≤ 2 * a i ^ 4 := by
    linarith [pow_le_pow_left₀ hb_pos.le (by linarith : b i ≤ a i) 4]
  have hdiv : (1 / 4 : ℝ) ≤ 2 * C * a i ^ 2 := by
    nlinarith [sq_pos_of_pos ha_pos, (by nlinarith : (1 / 4 : ℝ) * a i ^ 2 ≤ (b i - a i) ^ 2).trans
      (hi_bd.trans (mul_le_mul_of_nonneg_left h4_up hC.le))]
  have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (8 * ((i : ℝ) + 1)))
  rw [show 2 * C * a i ^ 2 * (8 * ((i : ℝ) + 1)) ^ 2 = 2 * C by
    dsimp only [a]; field_simp] at hmul
  nlinarith [Nat.le_ceil C, sq_nonneg (i : ℝ)]

private abbrev twoNodeAdj : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private lemma isWeightedAdjMatrix_twoNodeAdj : IsWeightedAdjMatrix twoNodeAdj :=
  isWeightedAdjMatrix_iff.mpr ⟨fun i ↦ by fin_cases i <;> rfl,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩
private lemma connected_twoNodeAdj :
    (supportGraph twoNodeAdj isWeightedAdjMatrix_twoNodeAdj).Connected := ⟨fun i j ↦ by
  fin_cases i <;> fin_cases j <;> [exact .refl _;
    exact SimpleGraph.Adj.reachable (by rw [supportGraph_adj]; norm_num);
    exact SimpleGraph.Adj.reachable (by rw [supportGraph_adj]; norm_num); exact .refl _]⟩
private lemma twoNode_step_inv (m k : ℕ) (hkm : k ≤ m) {u₀ u₁ : ℝ} (hu0 : 0 ≤ u₀)
    (hu1 : (7 / 8 : ℝ) + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k ≤ u₁) :
    0 ≤ (1 - errataGainA m - errataGainB m) * u₀ + errataGainB m * u₁ ∧
      (7 / 8 : ℝ) + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) ≤
        errataGainB m * u₀ + (1 - errataGainB m) * u₁ := by
  set p : ℝ := (1 / 2 : ℝ) ^ k
  have ha_le : errataGainA m ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb0 : 0 ≤ errataGainB m := by dsimp only [errataGainB]; positivity
  have hb_p : errataGainB m ≤ (1 / 16 : ℝ) * p := by
    rw [show errataGainB m = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m by
      dsimp only [errataGainB]; simp [one_div, inv_pow, mul_comm]]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm) (by norm_num)
  refine ⟨by nlinarith, ?_⟩; rw [show (1 / 2 : ℝ) ^ (k + 1) = p / 2 by rw [pow_succ]; ring]
  nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1), mul_nonneg (sub_nonneg.mpr hb_p) hp0]
private noncomputable def scalarErr : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 => let u := scalarErr k
      ((1 - errataGainA k - errataGainB k) * u.1 + errataGainB k * u.2,
        errataGainB k * u.1 + (1 - errataGainB k) * u.2)
private lemma seven_eighths_le_scalarErr_snd (k : ℕ) : (7 / 8 : ℝ) ≤ (scalarErr k).2 := by
  suffices h : 0 ≤ (scalarErr k).1 ∧
      (7 / 8 : ℝ) + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k ≤ (scalarErr k).2 by
    linarith [h.2, show (0 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k by positivity]
  induction k with
  | zero => simp only [scalarErr, pow_zero]; norm_num
  | succ k ih => exact twoNode_step_inv k k (le_refl k) ih.1 ih.2
private lemma genSigma_const {Ω U : Type*} (τ : TopologicalSpace U) (u₀ : U) :
    genSigma τ (fun _ : Ω ↦ u₀) = ⊥ := by
  rw [eq_bot_iff]; intro A hA; rw [genSigma_def] at hA; obtain ⟨B, _, rfl⟩ := hA
  rw [MeasurableSpace.measurableSet_bot_iff]
  by_cases h : u₀ ∈ B <;> [exact Or.inr (by ext; simp [h]); exact Or.inl (by ext; simp [h])]
private lemma isRandomElement_const {U : Type*} {τ : TopologicalSpace U} (u₀ : U)
    (hu₀ : @IsClosed U τ {u₀}) : IsRandomElement P₀ τ (fun _ : Ω₀ ↦ u₀) :=
  isRandomElement_iff.mpr ⟨@measurable_const U Ω₀ (@borel U τ) inferInstance u₀,
    isAlmostSeparablyValued_iff.mpr ⟨{u₀}, ⟨{u₀}, countable_singleton u₀, @subset_closure U τ _⟩,
      hu₀, univ, MeasurableSet.univ, measure_univ, fun _ _ ↦ rfl⟩⟩
private lemma isIIDRandomElemSeq_const {U : Type*} {τ : TopologicalSpace U} (u₀ : U)
    (hu₀ : @IsClosed U τ {u₀}) : IsIIDRandomElemSeq P₀ τ (fun _ _ ↦ u₀) := by
  rw [isIIDRandomElemSeq_iff, areMutuallyIndep_iff]
  refine ⟨⟨fun _ ↦ isRandomElement_const u₀ hu₀, fun s B _ ↦ ?_⟩, fun _ ↦ rfl⟩
  by_cases hall : ∀ j ∈ s, u₀ ∈ B j
  · rw [show (⋂ j ∈ s, (fun _ : Ω₀ ↦ u₀) ⁻¹' B j) = univ by
        ext; exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iInter₂.mpr hall⟩,
      measure_univ, Finset.prod_eq_one fun j hj ↦ by simp [hall j hj]]
  · push Not at hall; obtain ⟨j₀, hj₀, hnot⟩ := hall
    rw [show (⋂ j ∈ s, (fun _ : Ω₀ ↦ u₀) ⁻¹' B j) = ∅ by
        ext; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨j₀, hj₀, hnot⟩, measure_empty, Finset.prod_eq_zero hj₀ (by simp [hnot])]
private lemma isMartingaleDiffSeq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω₀)) :
    IsMartingaleDiffSeq P₀ ℱ (fun _ _ ↦ (0 : E)) :=
  isMartingaleDiffSeq_iff.mpr ⟨isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr
    ⟨ℱ.le, fun _ _ h ↦ ℱ.mono h⟩, fun k ↦ inL0Sub_iff.mpr ⟨ℱ.le k, aestronglyMeasurable_zero⟩⟩,
    fun _ ↦ integrable_zero _ _ _, fun _ ↦ EventuallyEq.of_eq condExp_zero⟩
private lemma isStrictlyPositive_id (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsStrictlyPositive (.id ℝ H) := isStrictlyPositive_iff.mpr
  ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_id,
    fun _ hg ↦ real_inner_self_pos.mpr hg⟩
private lemma not_consistent_of_node_err_ge {X : Type*} [SeminormedAddCommGroup X]
    {f : ℕ → Ω₀ → NodeSpace (Fin 2) X} {f₀ : X}
    (herr : ∀ k (ω : Ω₀), (7 / 8 : ℝ) ≤ ‖(f k ω).ofLp 1 - f₀‖) :
    ¬IsMeanSquareConsistent P₀ f f₀ ∧ ¬IsAlmostSurelyConsistent P₀ f f₀ := by
  refine ⟨fun hmsc ↦ ?_, fun hasc ↦ ?_⟩
  · obtain ⟨hint, htend⟩ := isMeanSquareConsistent_iff.mp hmsc 1
    refine not_le_of_gt (by norm_num : (0 : ℝ) < 49 / 64) (ge_of_tendsto' htend fun k ↦ ?_)
    rw [show (49 / 64 : ℝ) = ∫ _ : Ω₀, (49 / 64 : ℝ) ∂P₀ by simp]
    exact integral_mono (integrable_const _) (hint k) fun ω ↦ by nlinarith [herr k ω]
  · have : (ae P₀).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P₀)
    obtain ⟨ω₀, hω₀⟩ := (isAlmostSurelyConsistent_iff.mp hasc 1).exists
    linarith [ge_of_tendsto' hω₀ fun k ↦ herr k ω₀]

/-! #### Section 3 2-node model and disproof -/

private abbrev State2 : Type := NodeSpace (Fin 2) ℝ
private abbrev Out2 : Type := PiLp 2 (fun _ : Fin 2 ↦ ℝ)
private noncomputable def sec3H₀ : Fin 2 → ℝ →L[ℝ] ℝ := fun i ↦ if i = 0 then .id ℝ ℝ else 0
private noncomputable abbrev sec3H : ℕ → ∀ _ : Fin 2, Ω₀ → ℝ →L[ℝ] ℝ := fun _ i _ ↦ sec3H₀ i
private noncomputable abbrev sec3V : ℕ → Ω₀ → Out2 := fun _ _ ↦ 0
private lemma sec3_hH (i : ℕ) : @Measurable Ω₀ (State2 →L[ℝ] Out2) inferInstance
    (strongOpBorel State2 Out2) (fun ω ↦ diagOp fun j ↦ sec3H i j ω) :=
  @measurable_const _ Ω₀ (strongOpBorel _ _) inferInstance (diagOp sec3H₀)
private lemma sec3_hv (i : ℕ) : @Measurable Ω₀ Out2 inferInstance (@borel Out2 inferInstance)
    (sec3V i) := @measurable_const _ Ω₀ (@borel _ inferInstance) inferInstance 0
private noncomputable abbrev sec3Filt : Filtration ℕ (inferInstance : MeasurableSpace Ω₀) :=
  algFiltration sec3H sec3V sec3_hH sec3_hv
private noncomputable abbrev sec3Iter : ℕ → Ω₀ → State2 :=
  decentralizedIter twoNodeAdj errataGainA errataGainB sec3H (measurementSeq sec3H (1 : ℝ) sec3V) 0
private lemma sec3_calH_norm : ‖diagOp sec3H₀‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  have hsq : ‖diagOp sec3H₀ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [diagOp_ofLp_apply, sec3H₀, Fin.isValue, ↓reduceIte, one_ne_zero,
      ContinuousLinearMap.id_apply, zero_apply, norm_zero, sq]
    linarith [mul_self_nonneg ‖u.ofLp 1‖]
  nlinarith [norm_nonneg (diagOp sec3H₀ u), norm_nonneg u]
private lemma sec3_algDrift_eval (k : ℕ) (ω : Ω₀) (u : State2) :
    (algDriftOp twoNodeAdj errataGainA errataGainB sec3H k ω u).ofLp 0 =
      errataGainA k * u.ofLp 0 + errataGainB k * (u.ofLp 0 - u.ofLp 1) ∧
    (algDriftOp twoNodeAdj errataGainA errataGainB sec3H k ω u).ofLp 1 =
      errataGainB k * (u.ofLp 1 - u.ofLp 0) := by
  simp only [algDriftOp_apply, add_apply, PiLp.add_apply, smul_apply, PiLp.smul_apply,
    ContinuousLinearMap.comp_apply, diagOp_adjoint_ofLp_apply, diagOp_ofLp_apply,
    kroneckerId_ofLp_apply, Fin.sum_univ_two, lapMatrix_apply_same,
    lapMatrix_apply_of_ne twoNodeAdj (by decide : (0 : Fin 2) ≠ 1),
    lapMatrix_apply_of_ne twoNodeAdj (by decide : (1 : Fin 2) ≠ 0), sec3H, sec3H₀, Fin.isValue,
    ↓reduceIte, one_ne_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id,
    zero_apply, map_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul]
  constructor <;> ring
private lemma sec3Iter_err (k : ℕ) (ω : Ω₀) : (7 / 8 : ℝ) ≤ ‖(sec3Iter k ω).ofLp 1 - 1‖ := by
  have hrec : 1 - (sec3Iter k ω).ofLp 0 = (scalarErr k).1 ∧
      1 - (sec3Iter k ω).ofLp 1 = (scalarErr k).2 := by
    induction k generalizing ω with
    | zero => simp [scalarErr]
    | succ k ih =>
      obtain ⟨h0, h1⟩ := ih ω; rw [decentralizedIter_ofLp_succ, decentralizedIter_ofLp_succ]
      simp only [sec3H, sec3H₀, sec3V, measurementSeq_apply, add_zero, stackedOp_ofLp_apply,
        Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_id, map_zero, zero_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_one, smul_eq_mul, scalarErr, ← h0, ← h1]; constructor <;> ring
  rw [Real.norm_eq_abs, abs_sub_comm, hrec.2]
  exact (seven_eighths_le_scalarErr_snd k).trans (le_abs_self _)

/-- **Section 3 un-absoluted `Condition3Unabs` counterexample (`ZLCL-arXiv-2026-3-30.tex`
L966–968, L1014–1060)**: Section 3 Lemma 3.2, Theorem 3.2, and Corollary 3.1 fail on a connected
2-node graph under `Condition3Unabs`. -/
theorem erratum_condition3Unabs_inconsistency_counterexample :
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Ω : Type := NullMeasurableSpace ℝ μ₁; let P : Measure Ω := μ₁.completion
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let a : ℕ → ℝ := fun k ↦ 1 / (8 * ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k ↦ 1 / (16 * (2 : ℝ) ^ k)
    ∃ (hA : IsWeightedAdjMatrix A) (H : ℕ → ∀ _ : Fin 2, Ω → ℝ →L[ℝ] ℝ)
      (v : ℕ → Ω → PiLp 2 (fun _ : Fin 2 ↦ ℝ))
      (hH : ∀ i, @Measurable Ω (NodeSpace (Fin 2) ℝ →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ))
        inferInstance (strongOpBorel (NodeSpace (Fin 2) ℝ) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
        (fun ω ↦ diagOp fun j ↦ H i j ω))
      (hv : ∀ i, @Measurable Ω (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) inferInstance
        (@borel (PiLp 2 (fun _ : Fin 2 ↦ ℝ)) inferInstance) (v i))
      (Hbar : Fin 2 → ℝ →L[ℝ] ℝ) (f₀ : ℝ) (fInit : NodeSpace (Fin 2) ℝ),
      let ℱ := algFiltration H v hH hv
      let f := decentralizedIter A a b H (measurementSeq H f₀ v) fInit
      IsProbabilityMeasure P ∧ P.IsComplete ∧ (supportGraph A hA).Connected ∧
        Condition1 a b ∧ Condition2 a b ∧ Condition3Unabs a b ∧ Assumption1 P H v ∧
        Assumption2 P ℱ v ∧ (∀ i : Fin 2, (Hbar i).IsPositive) ∧
        IsStrictlyPositive (∑ i : Fin 2, Hbar i) ∧
        (∀ x : ℕ → Ω → ℝ, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * 1)) x → IsLpBounded P 2 x →
          ∀ j : Fin 2, Summable fun k : ℕ ↦ ∫ ω, ‖Hbar j (x k ω) -
            ∑ s ∈ Finset.Ico (k * 1) ((k + 1) * 1),
              P[fun ω' ↦ (H s j ω').adjoint (H s j ω' (x k ω')) | prevSigma ℱ (k * 1)] ω‖ ^ 2 ∂P) ∧
        (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ k : ℕ, (fun ω ↦ (P[fun ω' ↦
          ‖(diagOp fun i ↦ H k i ω').adjoint ∘L diagOp fun i ↦ H k i ω'‖ ^ (2 ^ max 1 2) |
            prevSigma ℱ k] ω) ^ ((1 : ℝ) / (2 ^ max 1 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ₀) ∧
        (∃ Γ : ℕ → ℝ, (∀ k, 0 ≤ Γ k) ∧ Summable Γ ∧ ∀ k : ℕ, P[fun ω ↦
          ‖ContinuousLinearMap.id ℝ (NodeSpace (Fin 2) ℝ) - (4 : ℝ) • algDriftOp A a b H k ω‖ |
            prevSigma ℱ k] ≤ᵐ[P] fun _ ↦ 1 + Γ k) ∧
        IsIIDRandomElemSeq P (strongOpTopology (NodeSpace (Fin 2) ℝ) (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
          (fun k ω ↦ diagOp fun i ↦ H k i ω) ∧
        IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (PiLp 2 (fun _ : Fin 2 ↦ ℝ))) v ∧
        Indep (⨆ k : ℕ, genSigma (strongOpTopology (NodeSpace (Fin 2) ℝ)
            (PiLp 2 (fun _ : Fin 2 ↦ ℝ))) (fun ω ↦ diagOp fun i ↦ H k i ω))
          (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (PiLp 2 (fun _ : Fin 2 ↦ ℝ)))
            (v k)) P ∧ (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ᵐ ω ∂P, ‖diagOp fun i ↦ H 0 i ω‖ ≤ ρ₀) ∧
        (∀ x : ℝ, x ≠ 0 → 0 < ∑ j : Fin 2, ∫ ω, ‖H 0 j ω x‖ ^ 2 ∂P) ∧
        ¬IsLpqStable P 2 2 ℱ (fun k ω ↦ .id ℝ (NodeSpace (Fin 2) ℝ) - algDriftOp A a b H k ω) ∧
        ¬IsMeanSquareConsistent P f f₀ ∧ ¬IsAlmostSurelyConsistent P f f₀ := by
  intro μ₁ Ω P A a b; obtain ⟨hC1, hC2, hC3u⟩ := errataGains_conditions
  obtain ⟨hnot_msc, hnot_asc⟩ := not_consistent_of_node_err_ge sec3Iter_err
  have hv_bot : (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace Out2) (sec3V k)) = ⊥ :=
    iSup_eq_bot.mpr fun _ ↦ genSigma_const _ 0
  refine ⟨isWeightedAdjMatrix_twoNodeAdj, sec3H, sec3V, sec3_hH, sec3_hv, sec3H₀, 1, 0,
    instIsProbP₀, inferInstance, connected_twoNodeAdj, hC1, hC2, hC3u, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    isIIDRandomElemSeq_const (diagOp sec3H₀) (isClosed_singleton_strongOp _),
    isIIDRandomElemSeq_const 0 isClosed_singleton, hv_bot ▸ indep_bot_right _,
    ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ sec3_calH_norm⟩, ?_, ?_, hnot_msc, hnot_asc⟩
  · simp only [assumption1_iff, isSOTRandomElement_iff, isNormRandomElement_iff]
    exact ⟨fun _ ↦ isRandomElement_const (stackedOp sec3H₀) (isClosed_singleton_strongOp _),
      fun _ ↦ isRandomElement_const 0 isClosed_singleton, hv_bot ▸ indep_bot_right _⟩
  · refine assumption2_iff.mpr ⟨isMartingaleDiffSeq_zero sec3Filt, fun _ ↦ MemLp.zero, 1,
      zero_lt_one, fun k ↦ ?_⟩
    rw [show (fun ω : Ω ↦ ‖sec3V k ω‖ ^ 2) = 0 by ext; simp [sec3V], condExp_zero]
    exact Eventually.of_forall fun _ ↦ zero_le_one
  · intro i; fin_cases i
    · exact (isStrictlyPositive_id ℝ).isPositive
    · exact ⟨fun _ _ ↦ by simp [sec3H₀],
        fun _ ↦ by simp [sec3H₀, ContinuousLinearMap.reApplyInnerSelf_apply]⟩
  · rw [show (∑ i : Fin 2, sec3H₀ i) = .id ℝ ℝ by rw [Fin.sum_univ_two]; simp [sec3H₀]]
    exact isStrictlyPositive_id ℝ
  · intro x hx_ad hx_bdd j
    rw [isAdaptiveSeq_iff] at hx_ad; rw [isLpBounded_iff] at hx_bdd; fin_cases j
    · refine (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦ (integral_eq_zero_of_ae ?_).symm
      rw [show Finset.Ico (k * 1) ((k + 1) * 1) = {k} by simp]
      simp only [Finset.sum_singleton, Nat.mul_one]
      obtain ⟨hm, hx_ae⟩ := inL0Sub_iff.mp (Nat.mul_one k ▸ hx_ad.2 k)
      have : IsFiniteMeasure (P₀.trim hm) := isFiniteMeasure_trim hm
      have hmk : x k =ᵐ[P₀] hx_ae.mk (x k) := ae_eq_of_ae_eq_trim hx_ae.ae_eq_mk
      have hce : P[x k | prevSigma sec3Filt k] =ᵐ[P] x k := ((condExp_congr_ae hmk).trans (by
        rw [condExp_of_stronglyMeasurable hm hx_ae.stronglyMeasurable_mk ((integrable_congr hmk).mp
          (Integrable.mono' ((integrable_const (1 : ℝ)).add (hx_bdd.2.1 k))
            ((hx_ae.stronglyMeasurable_mk.mono hm).aestronglyMeasurable.congr hmk.symm)
            (Eventually.of_forall fun ω ↦ by
              rw [Pi.add_apply, Real.rpow_two]; nlinarith [sq_nonneg (‖x k ω‖ - 1)])))])).trans
        hmk.symm
      rw [show (fun ω' : Ω ↦ (sec3H k ⟨0, Nat.zero_lt_two⟩ ω').adjoint
        (sec3H k ⟨0, Nat.zero_lt_two⟩ ω' (x k ω'))) = x k by
        ext; simp [sec3H, sec3H₀, ContinuousLinearMap.adjoint_id]]
      filter_upwards [hce] with ω hω; simp [sec3H₀, hω]
    · simp [sec3H, sec3H₀]
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    set c : ℝ := ‖(diagOp sec3H₀).adjoint ∘L diagOp sec3H₀‖ ^ (2 ^ max 1 2)
    have hop : ‖(diagOp sec3H₀).adjoint ∘L diagOp sec3H₀‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul ((LinearIsometryEquiv.norm_map
        ContinuousLinearMap.adjoint (diagOp sec3H₀)).trans_le sec3_calH_norm)
        sec3_calH_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    change (fun ω ↦ (P[fun _ : Ω ↦ c | prevSigma sec3Filt k] ω) ^ _) ≤ᵐ[P] _
    rw [condExp_const (prevSigma_le_ambient sec3Filt k) c]
    exact Eventually.of_forall fun _ ↦ (Real.rpow_le_rpow (by positivity)
      (pow_le_one₀ (norm_nonneg _) hop) (by positivity)).trans_eq (Real.one_rpow _)
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_refl 0, summable_zero, fun k ↦ ?_⟩; let ω₀ : Ω₀ := default
    set M := .id ℝ State2 - (4 : ℝ) • algDriftOp twoNodeAdj errataGainA errataGainB sec3H k ω₀
    have hM_le : ‖M‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound M zero_le_one fun u ↦ ?_; rw [one_mul]
      set u₀ := u.ofLp 0; set u₁ := u.ofLp 1; set α := 4 * errataGainA k; set β := 4 * errataGainB k
      have hα0 : 0 ≤ α := by dsimp only [α, errataGainA]; positivity
      have hβ0 : 0 ≤ β := by dsimp only [β, errataGainB]; positivity
      have hα_le : α ≤ 1 / 2 := by
        dsimp only [α, errataGainA]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
          (by linarith [Nat.cast_nonneg (α := ℝ) k] : (8 : ℝ) ≤ 8 * ((k : ℝ) + 1))]
      have hβ_le : β ≤ 1 / 4 := by
        dsimp only [β, errataGainB]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16)
          (by linarith [nat_succ_le_two_pow k] : (16 : ℝ) ≤ 16 * (2 : ℝ) ^ k)]
      have hM : (M u).ofLp 0 = (1 - α - β) * u₀ + β * u₁ ∧
          (M u).ofLp 1 = β * u₀ + (1 - β) * u₁ := by
        simp only [M, sub_apply, ContinuousLinearMap.id_apply, smul_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, (sec3_algDrift_eval k ω₀ u).1,
          (sec3_algDrift_eval k ω₀ u).2, α, β, u₀, u₁]; constructor <;> ring
      have hsq : ‖M u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp_rw [Real.norm_eq_abs, sq_abs]; rw [hM.1, hM.2]
        change ((1 - α - β) * u₀ + β * u₁) ^ 2 + (β * u₀ + (1 - β) * u₁) ^ 2 ≤ u₀ ^ 2 + u₁ ^ 2
        nlinarith [mul_nonneg (mul_nonneg hα0 (by linarith : 0 ≤ 2 - α - β)) (sq_nonneg u₀),
          mul_nonneg (mul_nonneg hβ0 (by linarith : 0 ≤ 2 - 2 * β - α)) (sq_nonneg (u₀ - u₁)),
          mul_nonneg (mul_nonneg hα0 hβ0) (sq_nonneg u₁)]
      nlinarith [norm_nonneg (M u), norm_nonneg u]
    rw [show (fun ω : Ω ↦ ‖.id ℝ State2 - (4 : ℝ) • algDriftOp A a b sec3H k ω‖) = fun _ ↦ ‖M‖ by
      ext ω; simp only [M, A, a, b, algDriftOp_apply, sec3H],
      condExp_const (prevSigma_le_ambient sec3Filt k) ‖M‖]
    exact Eventually.of_forall fun _ ↦ hM_le.trans_eq (add_zero 1).symm
  · intro x hx; rw [Fin.sum_univ_two]; simp only [sec3H, sec3H₀, Fin.isValue, ↓reduceIte,
      one_ne_zero, ContinuousLinearMap.id_apply, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_const, probReal_univ, one_smul, add_zero]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  · intro hstab; rw [isLpqStable_iff] at hstab
    let x0 : State2 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ)); let ω₀ : Ω₀ := default
    have hprod_lb : ∀ m, (7 / 8 : ℝ) ≤
        ((opProd (fun k ↦ .id ℝ State2 - algDriftOp A a b sec3H k ω₀) m 1) x0).ofLp 1 := by
      intro m; suffices h : 0 ≤ ((opProd (fun k ↦ .id ℝ State2 -
            algDriftOp twoNodeAdj errataGainA errataGainB sec3H k ω₀) m 1) x0).ofLp 0 ∧
          (7 / 8 : ℝ) + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m ≤ ((opProd (fun k ↦ .id ℝ State2 -
            algDriftOp twoNodeAdj errataGainA errataGainB sec3H k ω₀) m 1) x0).ofLp 1 by
        linarith [h.2, show (0 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m by positivity]
      induction m with
      | zero => simp [x0]; norm_num
      | succ m ih =>
        rw [opProd_def, opProdIco_succ_right _ (Nat.succ_pos m), ← opProd_def,
          ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
          PiLp.sub_apply, (sec3_algDrift_eval (m + 1) ω₀ _).1, (sec3_algDrift_eval (m + 1) ω₀ _).2]
        have hinv := twoNode_step_inv (m + 1) m (Nat.le_succ m) ih.1 ih.2
        exact ⟨by linarith [hinv.1], by linarith [hinv.2]⟩
    refine not_le_of_gt (by norm_num : (0 : ℝ) < 49 / 64)
      (ge_of_tendsto' ((hstab.2.2.2 (fun _ _ ↦ x0)
        (isAdaptiveSeq_iff.mpr ⟨isFilterSeq_iff.mpr ⟨sec3Filt.le, fun _ _ h ↦ sec3Filt.mono h⟩,
          fun k ↦ inL0Sub_iff.mpr ⟨sec3Filt.le k, aestronglyMeasurable_const⟩⟩)
        (isLpBounded_iff.mpr ⟨zero_lt_two, fun _ ↦ integrable_const (‖x0‖ ^ (2 : ℝ)),
          ∫ _, ‖x0‖ ^ (2 : ℝ) ∂P₀, fun _ ↦ le_refl _⟩) 0).2) fun m ↦ ?_)
    rw [show (fun ω : Ω₀ ↦ ‖(opProd (fun k ↦ .id ℝ State2 - algDriftOp A a b sec3H k ω)
        m (0 + 1)) x0‖ ^ (2 : ℝ)) = fun _ ↦
        ‖opProd (fun k ↦ .id ℝ State2 - algDriftOp A a b sec3H k ω₀) m 1 x0‖ ^ (2 : ℝ) by
        ext ω; simp only [algDriftOp_apply, sec3H],
      integral_const, probReal_univ, one_smul, Real.rpow_two, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two]; simp_rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (((opProd (fun k ↦ .id ℝ State2 -
      algDriftOp A a b sec3H k ω₀) m 1) x0).ofLp 0), hprod_lb m]

/-! #### Section 4 RKHS counterpart on `RKHS.OfKernel` -/

private def idKernel : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) := Matrix.diagonal fun _ ↦ .id ℝ ℝ
private local instance instFactPosSemidefIdKernel : Fact idKernel.PosSemidef := ⟨by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨by ext i j : 2; fin_cases i <;> fin_cases j <;> simp [idKernel,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id], fun vv ↦ ?_⟩
  simp_rw [show ∀ x w, (vv.sum fun x' w' ↦ ⟪idKernel x' x w, w'⟫_ℝ) =
      ∑ x' : Fin 2, ⟪idKernel x' x w, vv x'⟫_ℝ from
    fun _ _ ↦ Finsupp.sum_fintype _ _ fun _ ↦ inner_zero_right _]
  rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]; simp only [idKernel, Matrix.diagonal_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    ContinuousLinearMap.id_apply, zero_apply, inner_zero_left, RCLike.re_to_real,
    real_inner_self_eq_norm_sq]; positivity⟩
private abbrev Hspace : Type := RKHS.OfKernel idKernel
private lemma rkhsSec_Hspace_apply (i j : Fin 2) : rkhsSec Hspace i j = if j = i then 1 else 0 := by
  rw [rkhsSec_apply, RKHS.OfKernel.kernel_ofKernel]; fin_cases i <;> fin_cases j <;> simp [idKernel]
private abbrev rkhsX : ℕ → Fin 2 → Ω₀ → Fin 2 := fun _ i _ ↦ i
private abbrev rkhsV : ℕ → Fin 2 → Ω₀ → ℝ := fun _ _ _ ↦ 0
private lemma rkhs_hx (s : ℕ) (i : Fin 2) (g : Hspace) :
    @Measurable Ω₀ ℝ inferInstance (@borel ℝ inferInstance) (fun ω ↦ g (rkhsX s i ω)) :=
  @measurable_const ℝ Ω₀ (@borel ℝ inferInstance) inferInstance (g i)
private lemma rkhs_hv (s : ℕ) (i : Fin 2) : @Measurable Ω₀ ℝ inferInstance (@borel ℝ inferInstance)
    (rkhsV s i) := @measurable_const ℝ Ω₀ (@borel ℝ inferInstance) inferInstance 0
private noncomputable def rkhsN (j : Fin 2) : Hspace →L[ℝ] Hspace :=
  rkhsRankOne (rkhsSec Hspace j) (rkhsSec Hspace j)
private noncomputable abbrev rkhsFilt : Filtration ℕ (inferInstance : MeasurableSpace Ω₀) :=
  rkhsFiltration (H := Hspace) rkhsX rkhsV rkhs_hx rkhs_hv
private noncomputable abbrev rkhsIt : ℕ → Ω₀ → NodeSpace (Fin 2) Hspace :=
  rkhsIter twoNodeAdj errataGainA errataGainB rkhsX
    (rkhsMeasurementSeq rkhsX (rkhsSec Hspace 0) rkhsV) 0
private lemma rkhsN_sum_id : (∑ j : Fin 2, rkhsN j) = .id ℝ Hspace := by
  ext g l; simp only [Fin.sum_univ_two, add_apply, ContinuousLinearMap.id_apply, rkhsN,
    rkhsRankOne_apply, inner_rkhsSec, RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, rkhsSec_Hspace_apply]; fin_cases l <;> simp
private lemma rkhsN_diff_zero (k : ℕ) (j : Fin 2) (ω : Ω₀) : rkhsN j -
    ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1), P₀[fun ω' ↦ rkhsRankOne (rkhsSec Hspace (rkhsX i j ω'))
      (rkhsSec Hspace (rkhsX i j ω')) | prevSigma rkhsFilt (k * 1)] ω = 0 := by
  rw [show Finset.Ico (k * 1) ((k + 1) * 1) = {k} by simp, Finset.sum_singleton]
  change rkhsN j - P₀[fun _ : Ω₀ ↦ rkhsN j | prevSigma rkhsFilt (k * 1)] ω = 0
  rw [condExp_const (prevSigma_le_ambient rkhsFilt (k * 1)) (rkhsN j), sub_self]
private lemma rkhsIt_rec (k : ℕ) (ω : Ω₀) :
    1 - (rkhsIt k ω).ofLp 0 0 = (scalarErr k).1 ∧ 1 - (rkhsIt k ω).ofLp 1 0 = (scalarErr k).2 := by
  induction k generalizing ω with
  | zero => simp [scalarErr]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih ω
    have hc0 := congrArg (RKHS.eval Hspace 0) (rkhsIter_ofLp_succ twoNodeAdj errataGainA
      errataGainB rkhsX (rkhsMeasurementSeq rkhsX (rkhsSec Hspace 0) rkhsV) 0 k ω 0)
    have hc1 := congrArg (RKHS.eval Hspace 0) (rkhsIter_ofLp_succ twoNodeAdj errataGainA
      errataGainB rkhsX (rkhsMeasurementSeq rkhsX (rkhsSec Hspace 0) rkhsV) 0 k ω 1)
    simp only [map_add, map_sub, map_smul, RKHS.eval_apply, rkhsX, rkhsV,
      rkhsMeasurementSeq_ofLp_apply, add_zero, rkhsSec_Hspace_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, smul_eq_mul] at hc0 hc1
    rw [hc0, hc1]; simp only [scalarErr, ← h0, ← h1]; constructor <;> ring
private lemma rkhsIt_err (k : ℕ) (ω : Ω₀) :
    (7 / 8 : ℝ) ≤ ‖(rkhsIt k ω).ofLp 1 - rkhsSec Hspace 0‖ := by
  set g : Hspace := (rkhsIt k ω).ofLp 1 - rkhsSec Hspace 0
  have hnorm0 : ‖rkhsSec Hspace 0‖ = 1 := by
    have hsq : ‖rkhsSec Hspace 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_rkhsSec, rkhsSec_Hspace_apply]; simp
    nlinarith [norm_nonneg (rkhsSec Hspace 0)]
  have hg : |g 0| ≤ ‖g‖ := by
    rw [← inner_rkhsSec g 0]
    exact (abs_real_inner_le_norm g (rkhsSec Hspace 0)).trans_eq (by rw [hnorm0, mul_one])
  refine ((seven_eighths_le_scalarErr_snd k).trans ?_).trans hg
  simp only [g, RKHS.coe_sub, Pi.sub_apply, rkhsSec_Hspace_apply, ↓reduceIte, abs_sub_comm,
    (rkhsIt_rec k ω).2, le_abs_self]

/-- **Section 4 RKHS un-absoluted `Condition3Unabs` counterexample (`ZLCL-arXiv-2026-3-30.tex`
L966–968, L1264–1312)**: Section 4 RKHS Theorem 4.1 and Corollaries 4.1–4.2 fail on a 2-node
graph and separable
`RKHS.OfKernel` with continuous kernel under `Condition3Unabs`. -/
theorem erratum_rkhs_condition3Unabs_inconsistency_counterexample :
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Ω : Type := NullMeasurableSpace ℝ μ₁; let P : Measure Ω := μ₁.completion
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let a : ℕ → ℝ := fun k ↦ 1 / (8 * ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k ↦ 1 / (16 * (2 : ℝ) ^ k)
    ∃ (hA : IsWeightedAdjMatrix A) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ) (x : ℕ → Fin 2 → Ω → Fin 2)
      (v : ℕ → Fin 2 → Ω → ℝ) (hx : ∀ s i (g : H),
        @Measurable Ω ℝ inferInstance (@borel ℝ inferInstance) (fun ω ↦ g (x s i ω)))
      (hv : ∀ s i, @Measurable Ω ℝ inferInstance (@borel ℝ inferInstance) (v s i))
      (N : Fin 2 → H →L[ℝ] H) (f₀ : H) (fInit : NodeSpace (Fin 2) H),
      let ℱ := rkhsFiltration (H := H) x v hx hv
      let f := rkhsIter A a b x (rkhsMeasurementSeq x f₀ v) fInit
      IsProbabilityMeasure P ∧ P.IsComplete ∧ (supportGraph A hA).Connected ∧
        TopologicalSpace.SeparableSpace H ∧
        Continuous (fun p : Fin 2 × Fin 2 ↦ RKHS.kernel H p.1 p.2 1) ∧
        Condition1 a b ∧ Condition2 a b ∧ Condition3Unabs a b ∧ Assumption3 P x v ∧
        Assumption4 P ℱ v ∧ Assumption5 H ∧ (∀ j : Fin 2, (N j).IsPositive) ∧
        IsStrictlyPositive (∑ j : Fin 2, N j) ∧
        (∀ g : ℕ → Ω → H, IsAdaptiveSeq P (fun k ↦ prevSigma ℱ (k * 1)) g → IsLpBounded P 2 g →
          ∀ j : Fin 2, Summable fun k : ℕ ↦ ∫ ω, ‖(N j - ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1),
            P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
              prevSigma ℱ (k * 1)] ω) (g k ω)‖ ^ 2 ∂P) ∧
        (∃ (μ₀ : ℝ) (τ : ℕ → ℝ), 0 < μ₀ ∧ (∀ k, 0 ≤ τ k) ∧ Summable τ ∧ ∀ (k : ℕ) (j : Fin 2),
          (fun ω ↦ ‖N j - ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1),
            P[fun ω' ↦ rkhsRankOne (rkhsSec H (x i j ω')) (rkhsSec H (x i j ω')) |
              prevSigma ℱ (k * 1)] ω‖ ^ 2) ≤ᵐ[P] fun _ ↦ μ₀ * τ k) ∧
        IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (Fin 2 → Fin 2))
          (fun k ω i ↦ x k i ω) ∧
        IsIIDRandomElemSeq P (inferInstance : TopologicalSpace (Fin 2 → ℝ)) (fun k ω i ↦ v k i ω) ∧
        Indep (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (Fin 2 → Fin 2))
            (fun ω i ↦ x k i ω))
          (⨆ k : ℕ, genSigma (inferInstance : TopologicalSpace (Fin 2 → ℝ)) (fun ω i ↦ v k i ω)) P ∧
        IsStrictlyPositive (bochnerExpect P fun ω ↦
          ∑ j : Fin 2, rkhsRankOne (rkhsSec H (x 0 j ω)) (rkhsSec H (x 0 j ω))) ∧
        ¬IsMeanSquareConsistent P f f₀ ∧ ¬IsAlmostSurelyConsistent P f f₀ ∧
        ¬(∀ (i : Fin 2) (z : Fin 2), ∀ᵐ ω ∂P,
          Tendsto (fun k ↦ (f k ω).ofLp i z) atTop (𝓝 (f₀ z))) := by
  intro μ₁ Ω P A a b; obtain ⟨hC1, hC2, hC3u⟩ := errataGains_conditions
  obtain ⟨hnot_msc, hnot_asc⟩ := not_consistent_of_node_err_ge rkhsIt_err
  have hid_strict : IsStrictlyPositive (.id ℝ Hspace) := isStrictlyPositive_id Hspace
  have hsep_Hspace : TopologicalSpace.SeparableSpace Hspace := by
    let M : Submodule ℝ Hspace := (Submodule.span ℝ (Set.range (rkhsSec Hspace))).topologicalClosure
    have hle : Submodule.span ℝ {RKHS.kerFun Hspace x v | (x) (v)} ≤ M := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, v, rfl⟩
      have hkx : rkhsSec Hspace x ∈ M :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self x))
      have hkv : RKHS.kerFun Hspace x v = v • rkhsSec Hspace x := by
        rw [rkhsSec_def, ← map_smul, smul_eq_mul, mul_one]
      rw [hkv]
      exact M.smul_mem v hkx
    have hMtop : M = ⊤ := top_unique <|
      (RKHS.kerFun_dense Hspace).symm.trans_le
        (Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_topologicalClosure _))
    have hsep_M : TopologicalSpace.IsSeparable (M : Set Hspace) := by
      simpa only [M, Submodule.topologicalClosure_coe] using
        ((countable_range (rkhsSec Hspace)).isSeparable.span (R := ℝ)).closure
    rw [hMtop, Submodule.top_coe] at hsep_M
    obtain ⟨D', hD'c, hD'd⟩ := hsep_M
    exact ⟨⟨D', hD'c, fun f ↦ hD'd (mem_univ f)⟩⟩
  refine ⟨isWeightedAdjMatrix_twoNodeAdj, Hspace, inferInstance, inferInstance, inferInstance,
    inferInstance, rkhsX, rkhsV, rkhs_hx, rkhs_hv, rkhsN, rkhsSec Hspace 0, 0, instIsProbP₀,
    inferInstance, connected_twoNodeAdj, hsep_Hspace, continuous_of_discreteTopology, hC1, hC2,
    hC3u, ?_, ?_, ?_, ?_, rkhsN_sum_id ▸ hid_strict, ?_, ⟨1, fun _ ↦ 0, zero_lt_one,
      fun _ ↦ le_refl 0, summable_zero,
      fun k j ↦ Eventually.of_forall fun ω ↦ by dsimp only; rw [rkhsN_diff_zero k j ω]; simp⟩,
    isIIDRandomElemSeq_const (id : Fin 2 → Fin 2) isClosed_singleton,
    isIIDRandomElemSeq_const (0 : Fin 2 → ℝ) isClosed_singleton, ?_, ?_, hnot_msc, hnot_asc, ?_⟩
  · simp only [assumption3_iff, isNormRandomElement_iff]
    exact ⟨fun _ i ↦ isRandomElement_const i isClosed_singleton,
      fun _ _ ↦ isRandomElement_const 0 isClosed_singleton,
      (iSup_eq_bot.mpr fun _ ↦ iSup_eq_bot.mpr fun _ ↦ genSigma_const _ (0 : ℝ)) ▸
        indep_bot_right _⟩
  · refine assumption4_iff.mpr ⟨fun _ ↦ isMartingaleDiffSeq_zero rkhsFilt, fun _ _ ↦ MemLp.zero, 1,
      zero_lt_one, fun i k ↦ ?_⟩
    rw [show (fun ω : Ω ↦ ‖rkhsV k i ω‖ ^ 2) = 0 by ext; simp [rkhsV], condExp_zero]
    exact Eventually.of_forall fun _ ↦ zero_le_one
  · rw [assumption5_iff, RKHS.OfKernel.kernel_ofKernel]; refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [idKernel]
  · intro j; refine ⟨fun u w ↦ ?_, fun u ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, rkhsN, rkhsRankOne_apply, real_inner_smul_left,
        real_inner_smul_right]; rw [real_inner_comm (rkhsSec Hspace j) w, mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      simp only [rkhsN, rkhsRankOne_apply, real_inner_smul_left, RCLike.re_to_real]
      rw [real_inner_comm (rkhsSec Hspace j) u]; exact mul_self_nonneg _
  · intro g _ _ j; refine (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
      (integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)).symm
    change ‖(rkhsN j - ∑ i ∈ Finset.Ico (k * 1) ((k + 1) * 1),
      P₀[fun ω' ↦ rkhsRankOne (rkhsSec Hspace (rkhsX i j ω')) (rkhsSec Hspace (rkhsX i j ω')) |
        prevSigma rkhsFilt (k * 1)] ω) (g k ω)‖ ^ 2 = 0
    rw [rkhsN_diff_zero k j ω, zero_apply, norm_zero, sq, mul_zero]
  · exact (iSup_eq_bot.mpr fun _ ↦ genSigma_const _ (0 : Fin 2 → ℝ)) ▸ indep_bot_right _
  · rw [bochnerExpect_apply, show (fun ω : Ω ↦
        ∑ j : Fin 2, rkhsRankOne (rkhsSec Hspace (rkhsX 0 j ω)) (rkhsSec Hspace (rkhsX 0 j ω))) =
        fun _ ↦ .id ℝ Hspace from funext fun _ ↦ rkhsN_sum_id,
      integral_const, probReal_univ, one_smul]; exact hid_strict
  · intro hpw; have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω₀, hω₀⟩ := (hpw 1 0).exists; simp only [rkhsSec_Hspace_apply, ↓reduceIte] at hω₀
    linarith [le_of_tendsto' hω₀ fun k : ℕ ↦
      (by linarith [seven_eighths_le_scalarErr_snd k, (rkhsIt_rec k ω₀).2] :
        (rkhsIt k ω₀).ofLp 1 0 ≤ 1 / 8)]

end Papers.arxiv_2303_11789
